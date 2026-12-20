#!/usr/bin/env python3
"""Deterministic checks that every change must pass before an agent turn ends.

  check.py fast FILE...   rules on the given files, in milliseconds
  check.py rules          rules on everything changed since the base (what CI runs)
  check.py full           rules, then the steps of gate.json that the change touches
  check.py selftest       prove that the rules still reject known-bad input

The rules look only at lines added since the merge base with the main branch,
so existing code passes and nothing new gets in.
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = subprocess.run(
    ["git", "-C", HERE, "rev-parse", "--show-toplevel"], capture_output=True, text=True
).stdout.strip() or os.path.dirname(os.path.dirname(HERE))
MAX_FINDINGS = 40

FIX = {
    "no-comment": (
        "Delete the comment; new comments are not accepted, except doc comments that state an item's contract. "
        "If it says what the code does, rename or extract a function so the code says it. "
        "If it says why a workaround is needed, remove the workaround by fixing its cause. "
        "If it records a real constraint, encode it as a type, an assertion or a test."
    ),
    "no-excuse": (
        "This doc comment excuses unfinished or patched-over code. "
        "Fix the cause now and state only the item's contract; "
        "work that must wait belongs in an issue, not in the source."
    ),
    "no-allow": (
        "Do not silence a lint, type error or check locally. Change the code so it passes. "
        "If the rule is wrong for the whole project, stop and ask the user to change the project configuration."
    ),
}

EXCUSE = re.compile(
    r"\b(todo|fixme|xxx|hack|workaround|work around|for now|temporar\w*|quick fix|band-?aid|kludge)\b",
    re.IGNORECASE,
)
SILENCER = re.compile(
    r"@ts-ignore|@ts-expect-error|@ts-nocheck|eslint-disable|biome-ignore|prettier-ignore|\bnoqa\b"
    r"|type:\s*ignore|pyright:\s*ignore|pylint:\s*disable|\bnolint\b|NOLINT|rustfmt::skip"
)
RUST_ALLOW = re.compile(r"#!?\[\s*(allow|expect)\s*\(")
RUST_RAW = re.compile(r"(?:br|cr|r)(#*)\"")
PY_STRING = re.compile(r"(?i)(?:rb|br|rf|fr|[rbuf])?(\"\"\"|'''|\"|')")
IDENT = re.compile(r"[A-Za-z0-9_]")
GO_DECL = re.compile(r"(func|type|var|const|package)\b")
GO_DIRECTIVE = re.compile(r"//(go:|export |line )|// \+build")
BACKTICK = chr(96)

LANGUAGE = {".rs": "rust", ".go": "go", ".py": "python", ".pyi": "python"}
for _suffix in (".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", ".c", ".h", ".cc", ".cpp", ".hpp", ".java", ".kt", ".swift"):
    LANGUAGE[_suffix] = "c"


def language_of(path):
    return LANGUAGE.get(os.path.splitext(path)[1])


def lex(text, language):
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

    def quoted(start, quote, escapes):
        j = start + len(quote)
        while j < n and not text.startswith(quote, j):
            j += 2 if escapes and text[j] == "\\" else 1
        end = min(j + len(quote), n)
        blank(start + len(quote), max(end - len(quote), start + len(quote)))
        return end

    python = language == "python"
    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
        elif python and c == "#":
            end = text.find("\n", i)
            end = n if end == -1 else end
            comments.append((line, line, False, text[i:end]))
            blank(i, end)
            i = end
        elif not python and text.startswith("//", i):
            end = text.find("\n", i)
            end = n if end == -1 else end
            body = text[i:end]
            doc = language == "rust" and ((body.startswith("///") and not body.startswith("////")) or body.startswith("//!"))
            comments.append((line, line, doc, body))
            blank(i, end)
            i = end
        elif not python and text.startswith("/*", i):
            depth = 1
            j = i + 2
            while j < n and depth:
                if language == "rust" and text.startswith("/*", j):
                    depth += 1
                    j += 2
                elif text.startswith("*/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            body = text[i:j]
            doc = (body.startswith("/**") and not body.startswith("/***") and body != "/**/") or (
                language == "rust" and body.startswith("/*!")
            )
            last = line + body.count("\n")
            comments.append((line, last, doc and language != "go", body))
            blank(i, j)
            line = last
            i = j
        elif python and c in "\"'rRbBuUfF" and (i == 0 or not IDENT.match(text[i - 1])) and PY_STRING.match(text, i):
            m = PY_STRING.match(text, i)
            j = quoted(m.start(1), m.group(1), True)
            line += text.count("\n", i, j)
            i = j
        elif language == "rust" and c in "rbc" and (i == 0 or not IDENT.match(text[i - 1])) and RUST_RAW.match(text, i):
            m = RUST_RAW.match(text, i)
            close = "\"" + m.group(1)
            j = text.find(close, m.end())
            j = n if j == -1 else j + len(close)
            blank(m.end(), j - len(close))
            line += text.count("\n", i, j)
            i = j
        elif c == "\"":
            j = quoted(i, "\"", True)
            line += text.count("\n", i, j)
            i = j
        elif c == BACKTICK and language in ("c", "go"):
            j = quoted(i, BACKTICK, language == "c")
            line += text.count("\n", i, j)
            i = j
        elif c == "'" and language == "rust":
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
        elif c == "'" and language in ("c", "go"):
            end = text.find("\n", i)
            end = n if end == -1 else end
            j = i + 1
            while j < end and text[j] != "'":
                j += 2 if text[j] == "\\" else 1
            if j < end:
                blank(i + 1, j)
                i = j + 1
            else:
                i += 1
        else:
            i += 1
    return comments, "".join(out)


def is_required(language, first, body):
    """Comments the toolchain itself reads, which no rule may forbid."""
    if first == 1 and body.startswith("#!"):
        return True
    if language == "python":
        return first <= 2 and "coding" in body
    if language == "go":
        return bool(GO_DIRECTIVE.match(body))
    if language == "c":
        return body.startswith("/// <reference")
    return False


def go_doc_lines(comments, rows):
    """Line comments that sit directly above a top-level Go declaration are its documentation."""
    whole = {first for first, last, _, body in comments if first == last and rows[first - 1].startswith("//")}
    doc = set()
    for number, row in enumerate(rows, 1):
        if GO_DECL.match(row):
            above = number - 1
            while above in whole:
                doc.add(above)
                above -= 1
    return doc


def findings_for(path, text, added):
    """Rule violations on the added lines of one source file, as (path, line, rule, excerpt)."""
    language = language_of(path)
    if language is None:
        return []
    comments, code = lex(text, language)
    rows = text.splitlines()
    go_doc = go_doc_lines(comments, rows) if language == "go" else set()
    found = []
    for first, last, doc, body in comments:
        hit = next((k for k in range(first, last + 1) if k in added), None)
        if hit is None or is_required(language, first, body):
            continue
        excerpt = body.splitlines()[0].strip()[:100]
        if SILENCER.search(body):
            found.append((path, hit, "no-allow", excerpt))
        elif not (doc or first in go_doc):
            found.append((path, hit, "no-comment", excerpt))
        elif EXCUSE.search(body):
            found.append((path, hit, "no-excuse", excerpt))
    if language == "rust":
        for number, row in enumerate(code.splitlines(), 1):
            if number in added and RUST_ALLOW.search(row):
                found.append((path, number, "no-allow", row.strip()[:100]))
    return sorted(found, key=lambda f: f[1])


def load_gate():
    with open(os.path.join(HERE, "gate.json"), encoding="utf-8") as handle:
        return json.load(handle)


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True)


def base_commit():
    wanted = os.environ.get("SLOP_GATE_BASE")
    for ref in [wanted] if wanted else load_gate().get("base", ["upstream/main", "origin/main"]):
        merge = git("merge-base", "HEAD", ref)
        if merge.returncode == 0:
            return merge.stdout.strip()
    sys.exit("slop-gate: no base commit; fetch the main branch or set SLOP_GATE_BASE")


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
        if language_of(rel) is None:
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


def cargo_packages(files):
    """Cargo packages owning the changed files; None means the whole workspace."""
    names = set()
    for rel in files:
        if rel in ("Cargo.toml", "Cargo.lock"):
            return None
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


def expand(step, files):
    """The step's argv with {cargo-packages} replaced; None when the step has nothing to run on."""
    touched = [rel for rel in files if not step.get("on") or rel.endswith(tuple(step["on"]))]
    if not touched:
        return None
    argv = []
    for word in step["argv"]:
        if word != "{cargo-packages}":
            argv.append(word)
            continue
        excluded = set(step.get("cargoExclude", []))
        packages = cargo_packages(touched)
        if packages is None:
            argv += ["--workspace", *[arg for name in sorted(excluded) for arg in ("--exclude", name)]]
        elif packages - excluded:
            argv += [arg for name in sorted(packages - excluded) for arg in ("-p", name)]
        else:
            return None
    return argv


def run_step(step, argv):
    done = subprocess.run(argv, cwd=os.path.join(ROOT, step.get("cwd", "")), capture_output=True, text=True)
    output = (done.stdout + done.stderr).rstrip()
    if done.returncode == 0 and not (step.get("failOnOutput") and output):
        return True
    tail = step.get("tail", 60)
    rows = output.splitlines()
    print(f"\n[{step['name']}] failed: {' '.join(argv)}")
    if len(rows) > tail:
        print(f"... {len(rows) - tail} earlier lines omitted; run the command to see them")
    print("\n".join(rows[-tail:]))
    if step.get("fix"):
        print(f"\nHow to fix [{step['name']}]: {step['fix']}")
    return False


def to_rel(path):
    return os.path.relpath(os.path.realpath(os.path.join(os.getcwd(), path)), os.path.realpath(ROOT))


def fast(paths):
    files = [rel for rel in map(to_rel, paths) if not rel.startswith("..")]
    return report_rules(rule_findings(base_commit(), files))


def rules():
    base = base_commit()
    return selftest(quiet=True) and report_rules(rule_findings(base, changed_files(base)))


def full():
    ok = selftest(quiet=True)
    base = base_commit()
    files = changed_files(base)
    ok = report_rules(rule_findings(base, files)) and ok
    for step in load_gate().get("steps", []):
        argv = expand(step, files)
        if argv is not None:
            ok = run_step(step, argv) and ok
    return ok


SAMPLES = {
    "sample.rs": (
        "//! crate doc\n/// item doc\nfn a() -> &'static str { \"http://not-a-comment\" } // trailing\n"
        "fn b<'x>(c: char) -> bool { c == '/' || c == '\\'' }\n/* block /* nested */ still */\n"
        "const R: &str = r#\"// raw \"quoted\" text\"#;\n#[allow(dead_code)]\n/// TODO: finish this later\nfn c() {}\n"
        "const S: &str = \"#[allow(unused)]\";\n/** block doc */\nfn d() {}\n",
        [(3, "no-comment"), (5, "no-comment"), (7, "no-allow"), (8, "no-excuse")],
    ),
    "sample.ts": (
        "/// <reference types=\"node\" />\n/** Adds. */\nexport const add = (a: number, b: number) => a + b; // sum\n"
        "const url = 'http://x//y';\nconst t = BT// not $(url) a commentBT;\n/* block */\n/** @ts-ignore */\n"
        "const q = \"it's // fine\";\n/** hack for now */\nconst z = 1;\n".replace("BT", BACKTICK),
        [(3, "no-comment"), (6, "no-comment"), (7, "no-allow"), (9, "no-excuse")],
    ),
    "sample.go": (
        "//go:build linux\n\n// Package sample does things.\npackage sample\n\n// Add adds.\n// It is exact.\nfunc Add(a, b int) int {\n"
        "\t// inner\n\ts := BT// rawBT\n\tr := '/'\n\t_ = s //nolint:errcheck\n\treturn a + b + int(r)\n}\n".replace("BT", BACKTICK),
        [(9, "no-comment"), (12, "no-allow")],
    ),
    "sample.py": (
        "#!/usr/bin/env python3\n\"\"\"Module doc # not a comment.\"\"\"\nimport os  # noqa: F401\n\n\ndef f():\n"
        "    '''Doc.'''\n    s = 'a # b'  # trailing\n    return r\"\\\\\" + s\n# stray\n",
        [(3, "no-allow"), (8, "no-comment"), (10, "no-comment")],
    ),
}


def selftest(quiet=False):
    ok = True
    for path, (text, expected) in SAMPLES.items():
        got = [(line, rule) for _, line, rule, _ in findings_for(path, text, set(range(1, 40)))]
        if got != expected or findings_for(path, text, set()) != []:
            print(f"[selftest] {path}: expected {expected}, got {got}")
            ok = False
    if not ok:
        print("How to fix [selftest]: a change to check.py weakened or broke a rule; restore it.")
    elif not quiet:
        print("slop-gate selftest: ok")
    return ok


def main(argv):
    if len(argv) >= 2 and argv[1] == "fast":
        ok = fast(argv[2:])
    elif argv[1:] == ["rules"]:
        ok = rules()
    elif argv[1:] == ["full"]:
        ok = full()
    elif argv[1:] == ["selftest"]:
        ok = selftest()
    else:
        sys.exit(__doc__)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main(sys.argv)
