#!/usr/bin/env python3
"""Deterministic checks that every change must pass before an agent turn ends.

  check.py fast FILE...   rules on the given files, in milliseconds
  check.py full           rules, cargo fmt, clippy and tests on everything changed since the base
  check.py rules          rules only on everything changed since the base (what CI runs)
  check.py selftest       prove that the rules still reject known-bad input

The rules look only at lines added since the merge base with upstream main,
so existing code passes and nothing new gets in.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MAX_FINDINGS = 40

FIX = {
    "no-comment": (
        "Delete the comment; new non-doc comments are not accepted. "
        "If it says what the code does, rename or extract a function so the code says it. "
        "If it says why a workaround is needed, remove the workaround by fixing its cause. "
        "If it records a real constraint, encode it as a type, an assertion or a test. "
        "A /// doc comment on an item may state that item's contract."
    ),
    "no-excuse": (
        "This doc comment excuses unfinished or patched-over code. "
        "Fix the cause now and state only the item's contract; "
        "work that must wait belongs in an issue, not in the source."
    ),
    "no-allow": (
        "Do not silence a lint locally. Change the code so the lint passes. "
        "If the lint is wrong for the whole project, stop and ask the user "
        "to change [workspace.lints] in Cargo.toml."
    ),
}

EXCUSE = re.compile(
    r"\b(todo|fixme|xxx|hack|workaround|work around|for now|temporar\w*|quick fix|band-?aid|kludge)\b",
    re.IGNORECASE,
)
ALLOW = re.compile(r"#!?\[\s*(allow|expect)\s*\(")
RAW_STRING = re.compile(r"(?:br|cr|r)(#*)\"")
IDENT = re.compile(r"[A-Za-z0-9_]")


def lex(text):
    """Return (comments, code): comments as (first_line, last_line, is_doc, body); code is text with comments and literals blanked."""
    comments = []
    out = list(text)
    n = len(text)
    i = 0
    line = 1

    def blank(start, end):
        for k in range(start, end):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
        elif text.startswith("//", i):
            end = text.find("\n", i)
            end = n if end == -1 else end
            body = text[i:end]
            doc = (body.startswith("///") and not body.startswith("////")) or body.startswith("//!")
            comments.append((line, line, doc, body))
            blank(i, end)
            i = end
        elif text.startswith("/*", i):
            depth = 1
            j = i + 2
            while j < n and depth:
                if text.startswith("/*", j):
                    depth += 1
                    j += 2
                elif text.startswith("*/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            body = text[i:j]
            doc = (body.startswith("/**") and not body.startswith("/***") and body != "/**/") or body.startswith("/*!")
            last = line + body.count("\n")
            comments.append((line, last, doc, body))
            blank(i, j)
            line = last
            i = j
        elif c == "\"":
            j = i + 1
            while j < n and text[j] != "\"":
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            blank(i + 1, j - 1)
            line += text.count("\n", i, j)
            i = j
        elif c in "rbc" and (i == 0 or not IDENT.match(text[i - 1])) and RAW_STRING.match(text, i):
            m = RAW_STRING.match(text, i)
            close = "\"" + m.group(1)
            j = text.find(close, m.end())
            j = n if j == -1 else j + len(close)
            blank(m.end(), j - len(close))
            line += text.count("\n", i, j)
            i = j
        elif c == "'":
            if i + 1 < n and text[i + 1] == "\\":
                j = text.find("'", i + 3)
                j = n if j == -1 else j + 1
                blank(i + 1, j - 1)
                i = j
            elif i + 2 < n and text[i + 2] == "'":
                blank(i + 1, i + 2)
                i += 3
            else:
                i += 1
        else:
            i += 1
    return comments, "".join(out)


def findings_for(path, text, added):
    """Rule violations on the added lines of one Rust file, as (path, line, rule, excerpt)."""
    comments, code = lex(text)
    found = []
    for first, last, doc, body in comments:
        hit = next((k for k in range(first, last + 1) if k in added), None)
        if hit is None:
            continue
        excerpt = body.splitlines()[0].strip()[:100]
        if not doc:
            found.append((path, hit, "no-comment", excerpt))
        elif EXCUSE.search(body):
            found.append((path, hit, "no-excuse", excerpt))
    for number, row in enumerate(code.splitlines(), 1):
        if number in added and ALLOW.search(row):
            found.append((path, number, "no-allow", row.strip()[:100]))
    return sorted(found, key=lambda f: f[1])


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True)


def base_commit():
    wanted = os.environ.get("SLOP_GATE_BASE")
    for ref in [wanted] if wanted else ["upstream/main", "origin/main"]:
        merge = git("merge-base", "HEAD", ref)
        if merge.returncode == 0:
            return merge.stdout.strip()
    sys.exit("slop-gate: no base commit; fetch upstream/main or origin/main, or set SLOP_GATE_BASE")


def added_lines(base, rel):
    """Line numbers of the working-tree file that the base does not have; None when the file is absent."""
    full = os.path.join(ROOT, rel)
    if not os.path.isfile(full):
        return None
    if git("cat-file", "-e", f"{base}:{rel}").returncode != 0:
        with open(full, encoding="utf-8", errors="replace") as handle:
            return set(range(1, handle.read().count("\n") + 2))
    added = set()
    for row in git("diff", "-U0", base, "--", rel).stdout.splitlines():
        m = re.match(r"@@ -\S+ \+(\d+)(?:,(\d+))? @@", row)
        if m:
            start = int(m.group(1))
            added.update(range(start, start + int(m.group(2) or "1")))
    return added


def changed_files(base):
    names = git("diff", "--name-only", "--diff-filter=ACMR", base).stdout.splitlines()
    names += git("ls-files", "--others", "--exclude-standard").stdout.splitlines()
    return sorted(set(names))


def rule_findings(base, files):
    found = []
    for rel in files:
        if not rel.endswith(".rs"):
            continue
        added = added_lines(base, rel)
        if not added:
            continue
        with open(os.path.join(ROOT, rel), encoding="utf-8", errors="replace") as handle:
            found += findings_for(rel, handle.read(), added)
    return found


def report_rules(found):
    if not found:
        return True
    for path, line, rule, excerpt in found[:MAX_FINDINGS]:
        print(f"{path}:{line}: [{rule}] {excerpt}")
    if len(found) > MAX_FINDINGS:
        print(f"... and {len(found) - MAX_FINDINGS} more")
    for rule in sorted({f[2] for f in found}):
        print(f"\nHow to fix [{rule}]: {FIX[rule]}")
    return False


def run(title, argv, tail=60):
    done = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True)
    if done.returncode == 0:
        return True
    rows = (done.stdout + done.stderr).rstrip().splitlines()
    print(f"\n[{title}] failed: {' '.join(argv)}")
    if len(rows) > tail:
        print(f"... {len(rows) - tail} earlier lines omitted; run the command to see them")
    print("\n".join(rows[-tail:]))
    return False


def packages_of(files):
    """Cargo packages owning the changed files; None means the whole workspace."""
    names = set()
    for rel in files:
        if rel in ("Cargo.toml", "Cargo.lock"):
            return None
        if not rel.endswith((".rs", ".toml", ".proto", ".yang")):
            continue
        folder = os.path.dirname(rel)
        while folder:
            manifest = os.path.join(ROOT, folder, "Cargo.toml")
            if os.path.isfile(manifest):
                with open(manifest, encoding="utf-8") as handle:
                    m = re.search(r"^\[package\][^\[]*?^name\s*=\s*\"([^\"]+)\"", handle.read(), re.M | re.S)
                if m:
                    names.add(m.group(1))
                    break
            folder = os.path.dirname(folder)
    return names


def to_rel(path):
    return os.path.relpath(os.path.realpath(os.path.join(os.getcwd(), path)), os.path.realpath(ROOT))


def fast(paths):
    files = [rel for rel in map(to_rel, paths) if not rel.startswith("..")]
    return report_rules(rule_findings(base_commit(), files))


def full():
    ok = selftest(quiet=True)
    files = changed_files(base_commit())
    ok = report_rules(rule_findings(base_commit(), files)) and ok
    packages = packages_of(files)
    if packages is not None and not packages:
        return ok
    if not run("cargo fmt", ["cargo", "fmt", "--all", "--", "--check"], tail=40):
        print("\nHow to fix [cargo fmt]: run `cargo fmt --all`.")
        ok = False
    scope = ["--workspace"] if packages is None else [arg for name in sorted(packages) for arg in ("-p", name)]
    ok = run("cargo clippy", ["cargo", "clippy", *scope, "--all-targets", "--", "-D", "warnings"]) and ok
    tested = ["--workspace", "--exclude", "bdd"] if packages is None else [arg for name in sorted(packages - {"bdd"}) for arg in ("-p", name)]
    if tested and os.environ.get("SLOP_GATE_TESTS", "1") != "0":
        ok = run("cargo test", ["cargo", "test", *tested], tail=80) and ok
    return ok


SAMPLE = """//! crate doc
/// item doc
fn a() -> &'static str { "http://not-a-comment" } // trailing
fn b<'x>(c: char) -> bool { c == '/' || c == '\\'' }
/* block /* nested */ still */
const R: &str = r#"// raw "quoted" text"#;
#[allow(dead_code)]
/// TODO: finish this later
fn c() {}
const S: &str = "#[allow(unused)]";
/** block doc */
fn d() {}
"""
EXPECTED = [(3, "no-comment"), (5, "no-comment"), (7, "no-allow"), (8, "no-excuse")]


def selftest(quiet=False):
    got = [(line, rule) for _, line, rule, _ in findings_for("sample.rs", SAMPLE, set(range(1, 20)))]
    if got == EXPECTED and findings_for("sample.rs", SAMPLE, set()) == []:
        if not quiet:
            print("slop-gate selftest: ok")
        return True
    print(f"[selftest] the rules no longer reject the known-bad sample: expected {EXPECTED}, got {got}")
    print("How to fix [selftest]: a change to tools/slop-gate/check.py weakened or broke a rule; restore it.")
    return False


def main(argv):
    if len(argv) >= 2 and argv[1] == "fast":
        ok = fast(argv[2:])
    elif argv[1:] == ["full"]:
        ok = full()
    elif argv[1:] == ["rules"]:
        ok = selftest(quiet=True) and report_rules(rule_findings(base_commit(), changed_files(base_commit())))
    elif argv[1:] == ["selftest"]:
        ok = selftest()
    else:
        sys.exit(__doc__)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main(sys.argv)
