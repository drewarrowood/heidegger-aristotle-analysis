# Addendum files, 7 December 2026

Raw output of the runs reported in the *Nachtrag / Addendum* section of `analysis.md`.

| File | What | Toolchain |
|---|---|---|
| `parity.lean`, `parity.out` | my own abstract-ultrafilter proof of the ω-parity point | Lean 4.36.0, core only |
| `Infinitesimals.out` | `Infinitesimals.lean` from the Newton–Leibniz dialogue (copy: `Infinitesimals.lean`) | Lean 4.34.1 + Mathlib `d13f23b7` (`russell-lean-check`) |
| `leibniz.out` | `lean/Leibniz.lean` from the same dialogue | same |
| `godelreply.out` | `GodelReplyCheck.lean` from the Gödel reply | same |
| `frames512.out` | Feynman's `lean-check-512-frames.lean` | same |
| `quantum.out` | `QuantumLogic/Audit.lean`, von Neumann project | Lean 4.34.1 + its own Mathlib |

Each `.out` begins with `lake`'s warning that the Mathlib directory "has local changes". Those are deleted benchmarking scripts under `scripts/bench/build/`, not Mathlib source. The `exit` / `done` line at the end is the shell's exit code of the run.
