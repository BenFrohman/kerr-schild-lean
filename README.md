# kerr-schild-lean

[![ci](https://github.com/BenFrohman/kerr-schild-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/BenFrohman/kerr-schild-lean/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.22.0-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.22.0%20(79e94a09)-blue)](lake-manifest.json)
[![axioms](https://img.shields.io/badge/axioms-propext%2C%20Classical.choice%2C%20Quot.sound-brightgreen)](VerifyAxioms.lean)
[![sorry](https://img.shields.io/badge/sorry-0-brightgreen)](scripts/check-banned.sh)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-a6ce39)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25262007-blue.svg)](https://doi.org/10.5281/zenodo.25262007)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25262007.svg)](https://doi.org/10.5281/zenodo.25262007)
[![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

A Lean 4 + Mathlib formalization of the **algebraic** structure of the Kerr-Schild ansatz
`g_{μν} = η_{μν} + 2 H k_μ k_ν`: the double-null property, the exactly linear inverse
`g^{μν} = η^{μν} − 2 H k^μ k^ν`, `det g = det η`, and index raising/lowering.

**Author:** Benjamin Stanley Frohman, Independent Researcher, Texas, United States,
[ORCID 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718).

## What is proved (and what is not)

Everything is pure linear algebra, over an arbitrary field `F` (for instance `ℝ`) and an
arbitrary finite index type `n` (the dimension is `Fintype.card n`). The background metric
`η` is a matrix; **symmetry** (`η.IsSymm`) and **invertibility** (`IsUnit η.det`) are explicit
hypotheses of the theorems that need them.

* `k` is a vector (components `k^μ`), `H` a scalar. The lowered covector is
  `k_μ = (η k)_μ`, so `g = η + 2H (ηk)(ηk)ᵀ`.
* **η-nullness of `k`, `η(k,k) = kᵀ η k = 0`, is an ASSUMPTION of the ansatz.** It is the Lean
  hypothesis `IsNull η k` and appears as an explicit hypothesis in every theorem that needs it
  (never as a conclusion). What is proved is that, *given* it, `k` is also null for `g`, the
  inverse is exactly linear, and `det g = det η`. Without it these fail, and the repository
  proves precisely that (see theorem group 6: for `H ≠ 0` the linear formula is an inverse **iff**
  `η(k,k) = 0`; and in general `g(k,k) = η(k,k)(1 + 2Hη(k,k))` and
  `det g = det η (1 + 2Hη(k,k))`).
* **Not claimed:** no curvature, Ricci or Einstein-equation statement, no vacuum solution, no
  statement about any particular spacetime. This repository formalizes the algebra of the
  ansatz only.

### Background note (no claim is proved)

The Kerr-Schild form is a classical ansatz in general relativity. This repository was motivated
by discussion of a Hopf-fibration-derived solution and Taub-NUT geometry. **Nothing about those
is formalized, claimed or checked here.** In particular this repository does not assert that any
Hopf-derived solution is locally Taub-NUT, and does not assert that Taub-NUT is a *single*
Kerr-Schild metric: Lorentzian Taub-NUT is generally understood in the literature to need a
*double* Kerr-Schild form (two null vectors), which is outside the scope of this formalization.

## Definitions (`KerrSchild/Defs.lean`)

`n` is a `Fintype` index type (with `DecidableEq` where an inverse is used), `F` a field.

```lean
def lower (η : Matrix n n F) (v : n → F) : n → F := η *ᵥ v                       -- v_μ = η_{μν} v^ν
noncomputable def raise (η : Matrix n n F) (w : n → F) : n → F := η⁻¹ *ᵥ w       -- w^μ = η^{μν} w_ν
def form (η : Matrix n n F) (v w : n → F) : F := v ⬝ᵥ (η *ᵥ w)                   -- η(v,w) = η_{μν} v^μ w^ν
def IsNull (η : Matrix n n F) (k : n → F) : Prop := form η k k = 0               -- η(k,k) = 0  (ASSUMPTION)
def kSchild (η : Matrix n n F) (H : F) (k : n → F) : Matrix n n F :=
  η + (2 * H) • vecMulVec (lower η k) (lower η k)                                -- g = η + 2H k♭ k♭ᵀ
noncomputable def linearInv (η : Matrix n n F) (H : F) (k : n → F) : Matrix n n F :=
  η⁻¹ - (2 * H) • vecMulVec k k                                                  -- η⁻¹ − 2H k kᵀ
```

## Theorems (exact Lean statements, copied from the sources)

Hypotheses named `hη : η.IsSymm` and `hdet : IsUnit η.det` say that `η` is symmetric and
invertible; `hk : IsNull η k` is the null assumption. Docstrings are omitted below; see the
sources.

### 1. Double-null: `g(k,k) = η(k,k) = 0` (nullness is a hypothesis)

```lean
theorem kSchild_isNull (η : Matrix n n F) (H : F) (k : n → F) (hk : IsNull η k) :
  IsNull (kSchild η H k) k
```

```lean
theorem double_null (η : Matrix n n F) (H : F) (k : n → F) (hk : IsNull η k) :
  form (kSchild η H k) k k = form η k k ∧ form η k k = 0
```

```lean
theorem form_kSchild_self (η : Matrix n n F) (H : F) (k : n → F) :
  form (kSchild η H k) k k = form η k k * (1 + 2 * H * form η k k)
```

```lean
theorem kSchild_mulVec_self_of_null (η : Matrix n n F) (H : F) (k : n → F) (hk : IsNull η k) :
  kSchild η H k *ᵥ k = η *ᵥ k
```

### 2. Raised and lowered vectors agree: `g⁻¹ k♭ = k`

```lean
theorem raise_kSchild_lower (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
  raise (kSchild η H k) (lower η k) = k
```

```lean
theorem raise_lower_kSchild (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) (v : n → F) :
  raise (kSchild η H k) (lower (kSchild η H k) v) = v
```

```lean
theorem lower_kSchild_self (η : Matrix n n F) (H : F) (k : n → F) (hk : IsNull η k) :
  lower (kSchild η H k) k = lower η k
```

### 3. Linear inverse: `g⁻¹ = η⁻¹ − 2H k kᵀ` (both sides, and with `Matrix.inv`)

```lean
theorem kSchild_mul_linearInv (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
  kSchild η H k * linearInv η H k = 1
```

```lean
theorem linearInv_mul_kSchild (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
  linearInv η H k * kSchild η H k = 1
```

```lean
theorem kSchild_inv (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
  (kSchild η H k)⁻¹ = η⁻¹ - (2 * H) • vecMulVec k k
```

```lean
theorem kSchild_det_isUnit (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
  IsUnit (kSchild η H k).det
```

### 4. Determinant: `det g = det η` (matrix determinant lemma)

```lean
theorem det_kSchild (η : Matrix n n F) (H : F) (k : n → F) (hdet : IsUnit η.det)
  (hk : IsNull η k) : (kSchild η H k).det = η.det
```

```lean
theorem det_kSchild_general (η : Matrix n n F) (H : F) (k : n → F) (hdet : IsUnit η.det) :
  (kSchild η H k).det = η.det * (1 + 2 * H * form η k k)
```

### 5. Raising and lowering consistency

```lean
theorem lower_raise (η : Matrix n n F) (hdet : IsUnit η.det) (w : n → F) :
  lower η (raise η w) = w
```

```lean
theorem raise_lower (η : Matrix n n F) (hdet : IsUnit η.det) (v : n → F) :
  raise η (lower η v) = v
```

```lean
theorem lower_raise_kSchild (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) (w : n → F) :
  lower (kSchild η H k) (raise (kSchild η H k) w) = w
```

```lean
theorem raise_kSchild (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) (α : n → F) :
  raise (kSchild η H k) α = raise η α - (2 * H * (k ⬝ᵥ α)) • k
```

```lean
theorem form_kSchild (η : Matrix n n F) (H : F) (k v w : n → F) :
  form (kSchild η H k) v w = form η v w + 2 * H * ((lower η k ⬝ᵥ v) * (lower η k ⬝ᵥ w))
```

```lean
theorem form_linearInv (η : Matrix n n F) (H : F) (k β α : n → F) :
  form (linearInv η H k) β α = form η⁻¹ β α - 2 * H * ((k ⬝ᵥ β) * (k ⬝ᵥ α))
```

```lean
theorem form_comm (η : Matrix n n F) (hη : η.IsSymm) (v w : n → F) :
  form η v w = form η w v
```

```lean
theorem lower_dotProduct (η : Matrix n n F) (hη : η.IsSymm) (v w : n → F) :
  lower η v ⬝ᵥ w = form η v w
```

### 6. The null hypothesis is necessary

```lean
theorem kSchild_mul_linearInv_general (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) :
  kSchild η H k * linearInv η H k
  = 1 - ((2 * H) * (2 * H) * form η k k) • vecMulVec (lower η k) k
```

```lean
theorem kSchild_mul_linearInv_iff (η : Matrix n n F) (H : F) (k : n → F)
  (hη : η.IsSymm) (hdet : IsUnit η.det) (h2 : (2 : F) ≠ 0) (hH : H ≠ 0) :
  kSchild η H k * linearInv η H k = 1 ↔ IsNull η k
```

### 7. Concrete Minkowski `diag(-1, 1, 1, 1)` over `ℝ`

```lean
theorem minkowski_isSymm : minkowski.IsSymm
```

```lean
theorem minkowski_mul_self : minkowski * minkowski = 1
```

```lean
theorem minkowski_inv : minkowski⁻¹ = minkowski
```

```lean
theorem minkowski_det : minkowski.det = -1
```

```lean
theorem minkowski_form (v w : Fin 4 → ℝ) :
  form minkowski v w = -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3
```

```lean
theorem minkowski_isNull_iff (k : Fin 4 → ℝ) :
  IsNull minkowski k ↔ k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = k 0 ^ 2
```

```lean
theorem nullExample_isNull : IsNull minkowski nullExample
```

```lean
theorem minkowski_double_null (H : ℝ) (k : Fin 4 → ℝ) (hk : IsNull minkowski k) :
  form (kSchild minkowski H k) k k = form minkowski k k ∧ form minkowski k k = 0
```

```lean
theorem minkowski_kSchild_inv (H : ℝ) (k : Fin 4 → ℝ) (hk : IsNull minkowski k) :
  (kSchild minkowski H k)⁻¹ = minkowski - (2 * H) • vecMulVec k k
```

```lean
theorem minkowski_kSchild_det (H : ℝ) (k : Fin 4 → ℝ) (hk : IsNull minkowski k) :
  (kSchild minkowski H k).det = -1
```

## Axioms and checks

CI runs, on every push and pull request: `lake build` (warnings or errors fail the job),
a scan for `sorry` / `admit` / `native_decide` / `axiom` declarations and file headers
(`scripts/check-banned.sh`), `VerifyAxioms.lean` (every declaration uses only `propext`,
`Classical.choice`, `Quot.sound`; no theorem has type `True`; 16 listed theorems are checked
to carry an explicit `IsNull` hypothesis), `PrintAxioms.lean` (built-in `#print axioms` on
every theorem, cross-checked against `VerifyAxioms`), and a kernel replay of every module with
`lean4checker`. The CI artifact `lean-verification-bundle-<sha>` contains the logs, an axiom
table and a kernel certificate.

## Pinned versions and rebuilding

* Lean toolchain: `leanprover/lean4:v4.22.0` (`lean-toolchain`)
* Mathlib: tag `v4.22.0`, commit `79e94a093aff4a60fb1b1f92d9681e407124c2ca` (`lake-manifest.json`)
* Kernel replay: the v4.22.0 toolchain ships no `leanchecker` binary, so CI builds
  `lean4checker` at its tag `v4.22.0` and replays every module.

```
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
lake env lean PrintAxioms.lean
```

## Layout

| File | Content |
|---|---|
| `KerrSchild/Defs.lean` | definitions |
| `KerrSchild/Basic.lean` | action of `g` on vectors; double-null |
| `KerrSchild/Inverse.lean` | linear inverse; necessity of the null hypothesis; `g⁻¹ k♭ = k` |
| `KerrSchild/Determinant.lean` | `det g` via the matrix determinant lemma |
| `KerrSchild/Index.lean` | raising / lowering consistency, bilinear forms |
| `KerrSchild/Minkowski.lean` | concrete `diag(-1,1,1,1)` and specialised theorems |

## Preprint and Zenodo DOI

Preprint: Benjamin Stanley Frohman, *The Kerr-Schild Ansatz over an Arbitrary Field: A Kernel-Certified Lean 4 Formalization of the Double-Null Property, the Exactly Linear Inverse and det g = det eta*,
version 1.0.1, published on Zenodo on 15 December 2026: [https://zenodo.org/records/25262007](https://zenodo.org/records/25262007).
Version DOI (cite this, the newest version) [10.5281/zenodo.25262007](https://doi.org/10.5281/zenodo.25262007); concept DOI (all versions)
[10.5281/zenodo.25222823](https://doi.org/10.5281/zenodo.25222823). The earlier v1.0 record is
[10.5281/zenodo.25222824](https://doi.org/10.5281/zenodo.25222824).

The preprint describes the verified build at commit `7a059a5`
(`7a059a56b17c29087bf6f009ceaad83dda6cd935`), the commit the paper cites, certified by CI run [49676115423](https://github.com/BenFrohman/kerr-schild-lean/actions/runs/49676115423)
(artifact `16944067217`), with 46 kernel-checked theorems, standard axioms only and 0 sorry.
Its Lean sources are identical to those at `ecde80f` (`ecde80fc43fdefe39dde3154b2e9d8fdf22c5f74`).
Later commits that change only documentation do not change that verified build.

Paper license: CC BY 4.0. Code license: Apache-2.0 (`LICENSE`, `NOTICE`).

## License, attribution, AI disclosure

Code: Apache-2.0 (see `LICENSE`, `NOTICE`). Copyright (c) 2026 Benjamin Stanley Frohman.
Cite with `CITATION.cff` and the exact commit. Prepared with AI assistance from Grok (a writing
and checking aid); Benjamin Stanley Frohman is the sole author and Grok is not an author.

## Truth Gate

The paper's principal statements are locked by an independent transcription in `TruthGate/Semantics.lean` and `truth-gate.lock.json`; see [TRUTH_GATE.md](TRUTH_GATE.md). The paper source is `paper/kerr-schild-preprint.tex` (CC BY 4.0).
