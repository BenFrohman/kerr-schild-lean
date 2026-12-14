/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

SPDX-License-Identifier: Apache-2.0

Definitions for the algebraic Kerr-Schild ansatz.

Setting: a field `F` (for instance `ℝ`), a finite index type `n` (the spacetime dimension is
`Fintype.card n`), a background metric `η : Matrix n n F` (symmetric and invertible are
hypotheses of the theorems, not part of the definitions), a scalar `H : F` and a vector
`k : n → F` (components `k^μ`).

* `lower η v = η v`  (index lowering,  `v_μ = η_{μν} v^ν`),
* `raise η w = η⁻¹ w`  (index raising, `w^μ = η^{μν} w_ν`),
* `form η v w = vᵀ η w`  (the bilinear form `η_{μν} v^μ w^ν`),
* `IsNull η k`  (`η_{μν} k^μ k^ν = 0`; an ASSUMPTION of the ansatz, never a conclusion),
* `kSchild η H k = η + 2 H k♭ k♭ᵀ`, that is `g_{μν} = η_{μν} + 2 H k_μ k_ν`,
  where `k_μ = (η k)_μ` is the lowered covector,
* `linearInv η H k = η⁻¹ - 2 H k kᵀ`, that is `η^{μν} - 2 H k^μ k^ν`.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import Mathlib

namespace KerrSchild

open Matrix

variable {n : Type*} [Fintype n] {F : Type*} [Field F]

/-- Index lowering with the metric `η`: `v_μ = η_{μν} v^ν`. -/
def lower (η : Matrix n n F) (v : n → F) : n → F := η *ᵥ v

/-- The bilinear form of the metric `η`: `η(v, w) = η_{μν} v^μ w^ν = vᵀ η w`. -/
def form (η : Matrix n n F) (v w : n → F) : F := v ⬝ᵥ (η *ᵥ w)

/-- The vector `k` is null for `η`: `η_{μν} k^μ k^ν = 0`.
This is an assumption of the Kerr-Schild ansatz; the theorems below take it as an explicit
hypothesis wherever it is needed. -/
def IsNull (η : Matrix n n F) (k : n → F) : Prop := form η k k = 0

/-- The Kerr-Schild metric `g_{μν} = η_{μν} + 2 H k_μ k_ν`, where `k_μ = (η k)_μ` is the
covector obtained by lowering the vector `k` with `η`. -/
def kSchild (η : Matrix n n F) (H : F) (k : n → F) : Matrix n n F :=
  η + (2 * H) • vecMulVec (lower η k) (lower η k)

section Inverse

variable [DecidableEq n]

/-- Index raising with the metric `η`: `w^μ = η^{μν} w_ν`, using the matrix inverse `η⁻¹`. -/
noncomputable def raise (η : Matrix n n F) (w : n → F) : n → F := η⁻¹ *ᵥ w

/-- The candidate linear inverse `η^{μν} - 2 H k^μ k^ν` of the Kerr-Schild metric. -/
noncomputable def linearInv (η : Matrix n n F) (H : F) (k : n → F) : Matrix n n F :=
  η⁻¹ - (2 * H) • vecMulVec k k

end Inverse

end KerrSchild
