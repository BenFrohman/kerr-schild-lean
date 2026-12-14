/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

SPDX-License-Identifier: Apache-2.0

Index raising and lowering for `η` and for the Kerr-Schild metric `g`.

Covers: raising and lowering are mutually inverse (for `η` and for `g`), `k♭` is the same covector
for `η` and `g` under nullness, the bilinear form of `g` and of its inverse in terms of those of
`η`, and the raising of an arbitrary covector with `g⁻¹`.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import KerrSchild.Determinant

namespace KerrSchild

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- Lowering is the left inverse of raising: `η (η⁻¹ w) = w`. -/
theorem lower_raise (η : Matrix n n F) (hdet : IsUnit η.det) (w : n → F) :
    lower η (raise η w) = w := by
  unfold raise lower
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv η hdet, Matrix.one_mulVec]

omit [DecidableEq n] in
/-- For a symmetric metric, `v_μ w^μ = η(v,w)`: lowering an index moves across the pairing. -/
theorem lower_dotProduct (η : Matrix n n F) (hη : η.IsSymm) (v w : n → F) :
    lower η v ⬝ᵥ w = form η v w := by
  unfold lower form
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hη, dotProduct_comm]

omit [DecidableEq n] in
/-- A symmetric metric gives a symmetric bilinear form. -/
theorem form_comm (η : Matrix n n F) (hη : η.IsSymm) (v w : n → F) :
    form η v w = form η w v := by
  rw [← lower_dotProduct η hη w v]
  exact dotProduct_comm _ _

omit [DecidableEq n] in
/-- **The bilinear form of `g`:** `g(v,w) = η(v,w) + 2 H (k♭·v)(k♭·w)`, that is
`g_{μν} v^μ w^ν = η_{μν} v^μ w^ν + 2 H (k_μ v^μ)(k_ν w^ν)`. -/
theorem form_kSchild (η : Matrix n n F) (H : F) (k v w : n → F) :
    form (kSchild η H k) v w = form η v w + 2 * H * ((lower η k ⬝ᵥ v) * (lower η k ⬝ᵥ w)) := by
  have h : form (kSchild η H k) v w = v ⬝ᵥ (kSchild η H k *ᵥ w) := rfl
  have h2 : form η v w = v ⬝ᵥ (η *ᵥ w) := rfl
  rw [h, kSchild_mulVec, dotProduct_add, dotProduct_smul, ← h2, smul_eq_mul, dotProduct_comm v]
  ring

omit [DecidableEq n] in
/-- **Lowering `k` with `g` or with `η` gives the same covector** (under nullness):
`g_{μν} k^ν = η_{μν} k^ν = k_μ`. -/
theorem lower_kSchild_self (η : Matrix n n F) (H : F) (k : n → F) (hk : IsNull η k) :
    lower (kSchild η H k) k = lower η k :=
  kSchild_mulVec_self_of_null η H k hk

/-- **Raising `k♭` with `g⁻¹` returns `k`**, with `k♭ = g k` the covector obtained by lowering
`k` with `g` itself: `g⁻¹ (g k) = k`. -/
theorem raise_lower_kSchild (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) (v : n → F) :
    raise (kSchild η H k) (lower (kSchild η H k) v) = v :=
  raise_lower _ (kSchild_det_isUnit η H k hη hdet hk) v

/-- Lowering with `g` undoes raising with `g⁻¹`: `g (g⁻¹ w) = w`. -/
theorem lower_raise_kSchild (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) (w : n → F) :
    lower (kSchild η H k) (raise (kSchild η H k) w) = w :=
  lower_raise _ (kSchild_det_isUnit η H k hη hdet hk) w

/-- **Raising an arbitrary covector with `g⁻¹`:** `g^{μν} α_ν = η^{μν} α_ν - 2 H k^μ (k^ν α_ν)`. -/
theorem raise_kSchild (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) (α : n → F) :
    raise (kSchild η H k) α = raise η α - (2 * H * (k ⬝ᵥ α)) • k := by
  unfold raise
  rw [kSchild_inv η H k hη hdet hk, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
    vecMulVec_mulVec_field, smul_smul]

omit [DecidableEq n] in
/-- **The bilinear form of the inverse metric on covectors**, with `linearInv = η⁻¹ - 2 H k kᵀ`:
`g^{μν} β_μ α_ν = η^{μν} β_μ α_ν - 2 H (k^μ β_μ)(k^ν α_ν)`. -/
theorem form_linearInv_aux (M : Matrix n n F) (H : F) (k β α : n → F) :
    form (M - (2 * H) • vecMulVec k k) β α = form M β α - 2 * H * ((k ⬝ᵥ β) * (k ⬝ᵥ α)) := by
  have h : form (M - (2 * H) • vecMulVec k k) β α = β ⬝ᵥ ((M - (2 * H) • vecMulVec k k) *ᵥ α) := rfl
  have h2 : form M β α = β ⬝ᵥ (M *ᵥ α) := rfl
  rw [h, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, vecMulVec_mulVec_field, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, ← h2, smul_eq_mul, smul_eq_mul, dotProduct_comm β k]
  ring

/-- The inverse metric on covectors, in terms of the background: for `g⁻¹ = η⁻¹ - 2 H k kᵀ`. -/
theorem form_linearInv (η : Matrix n n F) (H : F) (k β α : n → F) :
    form (linearInv η H k) β α = form η⁻¹ β α - 2 * H * ((k ⬝ᵥ β) * (k ⬝ᵥ α)) :=
  form_linearInv_aux η⁻¹ H k β α

end KerrSchild
