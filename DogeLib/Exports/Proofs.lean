module

public import DogeLib.Block.Exports.Proofs

/-!
# `DogeLib.Exports.Proofs`

Root of the `ExportProofs` Lake library: theorems that relate code of the `Exports` library to the specification.
`lake exe check-decls` imports this module.
`DogeLib.Proofs` and `DogeLib.Exports` do not import it, so a project that imports the proofs of the specification loads no oracle code.
-/
