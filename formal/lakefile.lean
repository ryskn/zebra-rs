import Lake
open Lake DSL

/-! Formal checks of zebra-rs against RFC requirements, Rust extracted with Charon + Aeneas.
Layout follows /home/ryskn/Zebra-rs/formal-aeneas (see its RECIPE.md): generated Lean in
`ZebraAeneas/<Task>/`, proofs beside it. The harness crates that the Lean is generated from stay
in `/home/ryskn/Zebra-rs/formal-aeneas/rust/<task>/<crate>/` (Srv6Isis: `rust/srv6_isis/isis_srv6`,
its `EXTRACT` copies from this checkout at the audited commit); regenerate with
`zaeneas <crate>.llbc -dest <this dir> -subdir /ZebraAeneas/<Task>`.
The Aeneas Lean library is the one of the local toolchain in /home/ryskn/Zebra-rs/tools;
`.lake/packages` is expected to link to the already built packages of formal-aeneas. -/

require aeneas from "/home/ryskn/Zebra-rs/tools/aeneas/backends/lean"

package «zebraFormal» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`weak.linter.dupNamespace, false⟩]

lean_lib «Srv6Isis» where
  roots := #[`ZebraAeneas.Srv6Isis]
  globs := #[.submodules `ZebraAeneas.Srv6Isis]
