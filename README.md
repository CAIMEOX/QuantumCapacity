# Uncomputability of Quantum Capacity

Lean 4 proof of the **uncomputability of ordinary unassisted quantum channel capacity** (including the quantum coding theorem, halting reduction, and fixed-error rational Choi bounds).

## Quick Start

With `elan`, Python 3, Git, and `curl` installed, run the following commands in the directory containing [lakefile.toml](lakefile.toml):

```sh
python3 prepare.py
lake exe cache get
lake build
```

The initial setup requires network access to fetch pinned upstream sources, Mathlib, and precompiled oleans. Subsequent builds only need `lake build`. If you already have a Mathlib cache matching [lake-manifest.json](lake-manifest.json), replace the first two commands with:

```sh
python3 prepare.py --cache /path/to/.lake/packages
lake build
```

Use `LEAN_NUM_THREADS=4 lake build` to limit parallelism. Individual targets can be built with, e.g., `lake build +QCStrict` or `lake build +QuantumCapacity.Noncomputability`. New files can simply `import QuantumCapacity`.

## Repository Layout

| Directory                           | Contents                                                                                                           |
| ----------------------------------- | ------------------------------------------------------------------------------------------------------------------ |
| [QuantumCapacity](QuantumCapacity/) | Quantum coding theorem, finite-action hardness, single-channel construction, computability proofs, and axiom audit |
| [QGap](QGap/)                       | Finite-action tests, signals, readback, and single-channel compilation lemmas                                      |
| [Operational](Operational/)         | Operational capacity interface, positive-definite rationalization, strict lower cuts, and summary theorem          |
| [patches](patches/)                 | Compatibility patches for pinned upstream libraries on the current Lean toolchain                                  |

## Main Theorems

[Noncomputability](QuantumCapacity/Noncomputability.lean) exports `QuantumCapacity.not_uniform : ¬ UniformApproximation`. An approximation program receives a valid finite channel description (of arbitrary dimension) together with a natural-number precision index `k`, and must output a rational number within `1/(k+1)` of the operational quantum capacity; it is allowed to diverge on invalid inputs. Capacity here is the ordinary entanglement-transmission capacity with arbitrary joint CPTP encoders and decoders, requiring valid codes at all sufficiently large blocklengths for every positive rate slack and error tolerance, with no shared entanglement, side communication, or feedback.

| Entry point                                      | Verified statement                                                                                                                                                                   |
| ------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `QuantumCapacity.Coding.capacity_eq_regularized` | For every finite-dimensional channel with nonempty input, operational quantum capacity equals the supremum of normalized maximum coherent information over all positive blocklengths |
| `QuantumCapacity.primitiveCompiler`              | A single primitive recursive program maps every positive-weight subgroup test and positive gap denominator to a valid Choi table and a rational threshold                            |
| `QuantumCapacity.haltingReduction`               | Computes a channel and rational cut `t` from each program `e` such that `Q ≥ t + 2` if `e` halts on input `0`, and `Q + 2 < t` otherwise                                             |
| `QuantumCapacity.not_two_bit_approximation`      | Even without a precision input, no partial recursive program approximates `Q` within `2` qubits per use on all valid inputs                                                          |

The default build also exports `QuantumCapacity.ordinary_capacity_result` from [QCStrict](Operational/QCStrict.lean), combining general uncomputability, impossibility of fixed 1-qubit approximation on positive-definite rational inputs, and recursive-enumerable completeness of three strict lower-cut sets (where the rational threshold is part of the input).

| Additional result                                                                                                                                                                                                                       | Entry point                                                |
| --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------- |
| No uniform approximation within any fixed finite additive error, even when inputs are given directly as rational real/imaginary pairs of positive-definite Choi matrices                                                                | [Grid.no_fixed_error](QuantumCapacity/RationalGap.lean)    |
| Even if a program is only required to halt on valid positive-definite rational inputs, no computable blocklength cutoff universally guarantees error at most `1` (allowing arbitrary re-selection of joint inputs at every blocklength) | [no_block_cutoff](QuantumCapacity/Blocks/Obstruction.lean) |
| Given a channel and a precision index, finitely many non-adaptive halting queries suffice to compute a valid rational approximation                                                                                                     | [computable_with_halting](QuantumCapacity/Oracle.lean)     |

You can inspect the definitions, statements, and axioms directly:

```lean
import QuantumCapacity
#print QuantumCapacity.UniformApproximation
#print QIT.Channel.IsAchievableQuantumRate
#check QuantumCapacity.haltingReduction
#print axioms QuantumCapacity.not_uniform
#check QuantumCapacity.ordinary_capacity_result
#check QuantumCapacity.no_block_cutoff
#check QuantumCapacity.computable_with_halting
```

**Scope and limitations.** Channel dimensions vary with the input; the theorem does not exhibit a single fixed channel whose capacity is an uncomputable real. Computability is formalized via Mathlib's `Primrec`, `Computable`, and `Partrec`, and the constructed compiler is not intended for numerical experiments. Local kernel verification is distinct from external mathematical peer review.

## Independent Kernel Replay

```sh
LEAN_NUM_THREADS=1 lake env lean -s 65536 --run replay.lean
```

[replay.lean](replay.lean) loads `QuantumCapacity.Noncomputability`, extracts the transitive closure of the main theorem, the fixed-error theorem, the halting reduction, and the coding theorem, rejects any non-standard axioms, `partial` definitions, or `unsafe` declarations, and re-checks the entire dependency graph in an empty kernel environment at trust level `0` via `Lean.Kernel.Environment.replay`. It is outside the proof library's import graph and uses the pinned Lean kernel. Pass a module name followed by fully qualified theorem names at the end of the command to replay a different target set. A full replay may take 10–20 minutes or longer.

## Setup and Maintenance

- **Mathlib cache:** [prepare.py](prepare.py) defaults to the local `.lake/` directory. When `--cache` is passed, it checks the Lean toolchain, Git remotes, and [lake-manifest.json](lake-manifest.json) commits before linking Mathlib (commit `69552756cd8a2d2d48763cf7279fd814d6a1224d`) and its 8 transitive dependencies. Avoid cleaning or updating linked packages in a shared cache.
- **Vendored upstream sources:** Four upstream archives are downloaded into `.lake/upstream/`. The script verifies their SHA-256 digests, extracts Lean sources and licenses, applies [patches/](patches/), and places the needed transitive closures in `.lake/vendor/`. If archives are already present, run `python3 prepare.py --offline`. All generated artifacts live under the git-ignored `.lake/` directory.
- **Syncing modules:** After adding or removing modules under `QGap/` or `Operational/`, run `python3 prepare.py --offline --sync-checks` and rebuild with `lake build`. This updates the module lists in [lakefile.toml](lakefile.toml) and the `QGap` import list in [Checks.lean](QuantumCapacity/Checks.lean).
- **Axiom audit:** Older upstream libraries may emit deprecation or style warnings. [Audit.lean](QuantumCapacity/Audit.lean) checks transitive axiom dependencies across all imported project theorems, axiom declarations, and listed upstream theorems; any axiom other than `propext`, `Classical.choice`, and `Quot.sound` (including `sorryAx`) fails the build. Explicit theorem hypotheses remain in their types and must be discharged separately.

## Vendored Upstream Proofs

| Pinned source                                                                                                                 | Used components                                                                                                                                                                                              |
| ----------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| [MIPRE `5926bdf`](https://github.com/vidick/MIPRE-formalization/tree/5926bdff5db621f44682a101007ef2fe3ae8d970)                | `MIPRE.TailoredMIP`: halting reduction, tailored games to finite actions, and computable soundness gap                                                                                                       |
| [MIPStarRE `5fc363b`](https://github.com/LionSR/MIPStarRE/tree/5fc363bc8b77b1a6bbdaaeea634f1b0f3ff0ad79)                      | Low-degree test `MIPStarRE.LDT.Test.mainFormal` and its dependencies required by `MIPRE`                                                                                                                     |
| [Lean-QIT `8a931d4`](https://github.com/QuAIR/Lean-QIT/tree/8a931d4bda61ba503cfc0728704cfef5dedf2cff)                         | Choi characterization, Stinespring dilation, data processing for relative entropy, strong subadditivity, Alicki–Fannes–Winter continuity, operational quantum capacity, and regularized coherent information |
| [lean-quantum `a1256b7`](https://github.com/Hayata-Yamasaki-Group/lean-quantum/tree/a1256b75b8df99c8b2112a771f5a470d5e06648e) | Finite-dimensional operator von Neumann entropy and continuous linear operator expressions (defined with natural logarithms; capacity interfaces convert uniformly to Lean-QIT's bit convention)             |

All four libraries are compiled from source under the pinned Lean toolchain. Compatibility patches address module paths, implicit arguments, matrix simplifications, finite-field polynomial lemmas, and probability mass functions. In particular, for `MIPStarRE`'s finite `PMF` usage, the patch constructs uniform distributions via `PMF.ofFinset` and proves normalization and pointwise values rather than relaxing uniformity. These patched ports have not been formally verified for cross-toolchain equivalence with their original upstream toolchains.

## Proof Architecture and Boundaries

- **Finite-action source:** [Words](QuantumCapacity/Words.lean) reconciles generator inversion conventions and out-of-range generators, proving agreement of word actions, stabilizer answers, and DNF tests. [Sofic](QuantumCapacity/Sofic.lean) extracts per-root soundness for positive-weight challenges, and [Hardness](QuantumCapacity/Hardness.lean) discharges the upstream halting input to obtain `QuantumCapacity.finiteActionGap`.
- **Coding theorem (no coding axiom):** [Channels](QuantumCapacity/Channels.lean) applies Winter's continuity bound to coherent information, and [Coding/Theorem](QuantumCapacity/Coding/Theorem.lean) proves `QuantumCapacity.Coding.capacity_eq_regularized` equating `QIT.Channel.quantumCapacity` and `QIT.Channel.regularizedCoherentInformation` (with `QuantumCapacity.capacity_le_iff_blocks` requiring no extra coding assumptions).
  - _Weak converse:_ [Coherent](QuantumCapacity/Coding/Coherent.lean), [Mixed](QuantumCapacity/Coding/Mixed.lean), and [Converse](QuantumCapacity/Coding/Converse.lean) establish `Coding.weak_converse` and `Coding.capacity_upper` via Stinespring dilation, conditional-entropy concavity, data processing, and Winter's bound, without invoking an exponential strong converse.
  - _Achievability:_ Follows the [decoupling approach](https://arxiv.org/abs/quant-ph/0702005) to match the [Lloyd–Shor–Devetak formula](https://arxiv.org/abs/quant-ph/0304127). [Transmission](QuantumCapacity/Coding/Transmission.lean) builds local encoders and decoders via two Uhlmann recoveries; [Normalize](QuantumCapacity/Coding/Normalize.lean) selects pre-normalized inputs using second moments of finite fourth-root-of-unity random matrices; [Smoothing](QuantumCapacity/Coding/Smoothing.lean) and [IID](QuantumCapacity/Coding/IID.lean) use two typical projections for all sufficiently large blocklengths; [Grouping](QuantumCapacity/Coding/Grouping.lean) blocks `n`-use superchannels and handles remainders by local preparation and discarding.
- **Signals, compiler, and operational separation:** [Source/Action](QuantumCapacity/Source/Action.lean) translates weighted finite-action tests to readback checks while preserving rejection rates. [Entropy/Principles](QuantumCapacity/Entropy/Principles.lean) and [Entropy/Winter](QuantumCapacity/Entropy/Winter.lean) discharge the low-side matrix entropy rules and the high-side hash continuity certificate. [Design](QuantumCapacity/Design.lean) packages the purification-projection isometry as a `QIT.ReferenceIsometry`, and [Compiler/Fixed](QuantumCapacity/Compiler/Fixed.lean) realizes letterwise signals with fixed auxiliary dimensions, incurring at most `1` bit of lower-bound loss and `3` bits of upper-bound error beyond the integer shift. [Source/Instance](QuantumCapacity/Source/Instance.lean) connects arbitrary positive-weight tests and gap denominators to `Problem.high_value` and `Problem.low_value` with a `2`-bit margin on each side of a rational threshold (returning a 1-dimensional channel when the legal alphabet is empty).
- **Input encoding and halting contradiction:** [Description](QuantumCapacity/Description.lean) encodes finite Choi matrices as integer lists over [Scalar](QuantumCapacity/Computability/Scalar.lean), a terminating syntax of closed algebraic expressions (natural numbers, field operations, conjugation, nonnegative real square roots, and roots of unity) proven to denote unique algebraic channels. [Computability/Table](QuantumCapacity/Computability/Table.lean) proves that row-major serialization preserves operational capacity. [Reduction](QuantumCapacity/Reduction.lean) and [Ordinary](QuantumCapacity/Ordinary.lean) derive uncomputability from `GapCompiler`, which is constructed at precision index `0` in [Program](QuantumCapacity/Computability/Program.lean).
- **No external unverified capacity preprints:** [Checks](QuantumCapacity/Checks.lean) retains the original module names and statements from `QGap`, and all hypotheses close in [Noncomputability](QuantumCapacity/Noncomputability.lean). No external comparison-order or exponential strong-converse preprints are used as axioms or conditional theorems.

## Constructive Pipeline: Raw Input to Channel Description

1. **Test decoding and alphabet enumeration:** [Track](QuantumCapacity/Computability/Track.lean) tracks primitive recursiveness over the raw input encoding. [Tests](QuantumCapacity/Computability/Tests.lean) and [Alphabet](QuantumCapacity/Computability/Alphabet.lean) parse the test, enumerate active prefixes, transitions, tables, and legal letters, and decide whether the legal alphabet is empty—without receiving any action size, proof object, or answer bits.
2. **Parameters and hash selection:** [Parameters](QuantumCapacity/Computability/Parameters.lean) computes the packing parameters. [Quadratic](QuantumCapacity/Computability/Quadratic.lean) and [Hash](QuantumCapacity/Computability/Hash.lean) use the identity `√u = γ⁶` to reduce the strict hash-energy comparison to rational-coefficient arithmetic over a shared `√(1 − u)`, selecting the first passing hash code.
3. **Signals, prices, and Gram factorization:** [Coordinates](QuantumCapacity/Computability/Coordinates.lean) and [Prices](QuantumCapacity/Computability/Prices.lean) compute representatives, letter fees, and the rational threshold from fixed enumerations. [Packets](QuantumCapacity/Computability/Packets.lean) generates exact matrix entries for both signal families, and [Elimination](QuantumCapacity/Computability/Elimination.lean) runs finite residual updates on expression tables (handling zero pivots) to produce algebraic Gram factors.
4. **Isometry and Choi serialization:** [Isometry](QuantumCapacity/Computability/Isometry.lean) computes each flagged dilation amplitude and sums over the environment. [Serialize](QuantumCapacity/Computability/Serialize.lean) outputs the full row-major Choi table and proves validity and operational capacity preservation; the empty-alphabet branch returns the fixed 1-dimensional channel with threshold `3`.
