/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

SPDX-License-Identifier: Apache-2.0

Basic algebra of the Kerr-Schild ansatz: the action of `g` on vectors and the double-null
property.

With `q = η(k,k)`, for ANY `η`, `H`, `k`:  `g k = (1 + 2 H q) η k`  and
`g(k,k) = q (1 + 2 H q)`.  Under the hypothesis `IsNull η k` (that is `q = 0`) this gives
`g(k,k) = η(k,k) = 0` (double-null).

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import KerrSchild.Defs

namespace KerrSchild

open Matrix

variable {n : Type*} [Fintype n] {F : Type*} [Field F]

theorem vecMulVec_mulVec_field (u v w : n → F) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype n] in
theorem smul_vecMulVec_field (c : F) (u v : n → F) :
    c • vecMulVec u v = vecMulVec u (c • v) := by
  ext i j
  simp [vecMulVec_apply, mul_left_comm]

/-- The action of `g` on an arbitrary vector: `g v = η v + 2 H (k♭ · v) k♭`. -/
theorem kSchild_mulVec (η : Matrix n n F) (H : F) (k v : n → F) :
    kSchild η H k *ᵥ v = η *ᵥ v + (2 * H * (lower η k ⬝ᵥ v)) • lower η k := by
  unfold kSchild
  rw [add_mulVec, smul_mulVec_assoc, vecMulVec_mulVec_field, smul_smul]

/-- `k♭ · k = η(k,k)`: the lowered covector contracted with `k` is the `η`-norm of `k`. -/
theorem lower_dotProduct_self (η : Matrix n n F) (k : n → F) :
    lower η k ⬝ᵥ k = form η k k := by
  unfold lower form
  exact dotProduct_comm _ _

/-- For every `k` (no nullness assumed): `g k = (1 + 2 H η(k,k)) η k`. -/
theorem kSchild_mulVec_self (η : Matrix n n F) (H : F) (k : n → F) :
    kSchild η H k *ᵥ k = (1 + 2 * H * form η k k) • lower η k := by
  rw [kSchild_mulVec, lower_dotProduct_self, add_smul, one_smul]
  rfl

/-- For every `k` (no nullness assumed): `g(k,k) = η(k,k) (1 + 2 H η(k,k))`. -/
theorem form_kSchild_self (η : Matrix n n F) (H : F) (k : n → F) :
    form (kSchild η H k) k k = form η k k * (1 + 2 * H * form η k k) := by
  have h1 : form (kSchild η H k) k k = k ⬝ᵥ (kSchild η H k *ᵥ k) := rfl
  have h2 : k ⬝ᵥ lower η k = form η k k := rfl
  rw [h1, kSchild_mulVec_self, dotProduct_smul, h2, smul_eq_mul, mul_comm]

/-- **Double-null (part 1).** If `k` is `η`-null, then `k` is `g`-null:
`g_{μν} k^μ k^ν = 0`. The hypothesis `IsNull η k` is an assumption of the ansatz. -/
theorem kSchild_isNull (η : Matrix n n F) (H : F) (k : n → F) (hk : IsNull η k) :
    IsNull (kSchild η H k) k := by
  unfold IsNull at hk ⊢
  rw [form_kSchild_self, hk]
  simp

/-- **Double-null (part 2).** If `k` is `η`-null, then `g(k,k) = η(k,k)`, and both vanish:
`g_{μν} k^μ k^ν = η_{μν} k^μ k^ν = 0`. -/
theorem double_null (η : Matrix n n F) (H : F) (k : n → F) (hk : IsNull η k) :
    form (kSchild η H k) k k = form η k k ∧ form η k k = 0 := by
  refine ⟨?_, hk⟩
  rw [form_kSchild_self, hk]
  simp

/-- Under `η`-nullness, `g k = η k`: lowering `k` with `g` gives the same covector as with `η`. -/
theorem kSchild_mulVec_self_of_null (η : Matrix n n F) (H : F) (k : n → F) (hk : IsNull η k) :
    kSchild η H k *ᵥ k = η *ᵥ k := by
  rw [kSchild_mulVec_self]
  unfold IsNull at hk
  rw [hk]
  simp [lower]

/-- The perturbation is symmetric when `η` is: `gᵀ = g`. -/
theorem kSchild_isSymm (η : Matrix n n F) (H : F) (k : n → F) (hη : η.IsSymm) :
    (kSchild η H k).IsSymm := by
  unfold kSchild
  unfold Matrix.IsSymm at hη ⊢
  rw [transpose_add, transpose_smul, transpose_vecMulVec, hη]

end KerrSchild
