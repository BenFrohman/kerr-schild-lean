/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

SPDX-License-Identifier: Apache-2.0

The linear inverse of the Kerr-Schild metric.

With `a = k♭ = η k`, `q = η(k,k)` and a symmetric `η` with unit determinant, for ANY `H`, `k`:
  `g * (η⁻¹ - 2 H k kᵀ) = 1 - 4 H² q (a kᵀ)`.
So the formula `g⁻¹ = η⁻¹ - 2 H k kᵀ` holds exactly when the null hypothesis `η(k,k) = 0` holds
(for `H ≠ 0` and `2 ≠ 0`): the hypothesis is both sufficient and necessary.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import KerrSchild.Basic

namespace KerrSchild

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

omit [DecidableEq n] in
theorem mul_vecMulVec_field (M : Matrix n n F) (u v : n → F) :
    M * vecMulVec u v = vecMulVec (M *ᵥ u) v := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

omit [DecidableEq n] in
theorem vecMulVec_mul_field (M : Matrix n n F) (u v : n → F) :
    vecMulVec u v * M = vecMulVec u (v ᵥ* M) := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- For a symmetric `η`, the lowered covector is the row vector: `(η k) ᵥ* η⁻¹ = k`. -/
theorem lower_vecMul_inv (η : Matrix n n F) (hη : η.IsSymm) (hdet : IsUnit η.det)
    (k : n → F) : lower η k ᵥ* η⁻¹ = k := by
  have h1 : lower η k = k ᵥ* η := by
    unfold lower
    rw [← Matrix.vecMul_transpose, hη]
  rw [h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv η hdet, Matrix.vecMul_one]

omit [DecidableEq n] in
/-- `k♭ · k = η(k,k)`, as used below. -/
theorem lower_dot_self (η : Matrix n n F) (k : n → F) :
    lower η k ⬝ᵥ k = form η k k := lower_dotProduct_self η k

/-- **The exact product** `g * (η⁻¹ - 2 H k kᵀ) = 1 - 4 H² η(k,k) (k♭ kᵀ)`, with no nullness
assumption; `η` symmetric with unit determinant. -/
theorem kSchild_mul_linearInv_general (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) :
    kSchild η H k * linearInv η H k
      = 1 - ((2 * H) * (2 * H) * form η k k) • vecMulVec (lower η k) k := by
  unfold kSchild linearInv
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_nonsing_inv η hdet,
    Matrix.mul_smul, mul_vecMulVec_field, Matrix.smul_mul, vecMulVec_mul_field,
    lower_vecMul_inv η hη hdet k, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
    lower_dot_self]
  have h : vecMulVec (lower η k) (form η k k • k) = form η k k • vecMulVec (lower η k) k := by
    rw [← smul_vecMulVec_field]
  rw [h]
  have e : η *ᵥ k = lower η k := rfl
  rw [e]
  module

/-- **Linear inverse (right).** Under the null hypothesis `η(k,k) = 0`:
`(η + 2 H k♭ k♭ᵀ) * (η⁻¹ - 2 H k kᵀ) = 1`. -/
theorem kSchild_mul_linearInv (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
    kSchild η H k * linearInv η H k = 1 := by
  rw [kSchild_mul_linearInv_general η H k hη hdet]
  unfold IsNull at hk
  rw [hk]
  simp

/-- **Linear inverse (left).** Under the null hypothesis:
`(η⁻¹ - 2 H k kᵀ) * (η + 2 H k♭ k♭ᵀ) = 1`. -/
theorem linearInv_mul_kSchild (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
    linearInv η H k * kSchild η H k = 1 :=
  Matrix.mul_eq_one_comm.mp (kSchild_mul_linearInv η H k hη hdet hk)

/-- Under the null hypothesis the Kerr-Schild metric is invertible. -/
theorem kSchild_det_isUnit (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
    IsUnit (kSchild η H k).det :=
  Matrix.isUnit_det_of_right_inverse (kSchild_mul_linearInv η H k hη hdet hk)

/-- **Linear inverse, stated with `Matrix.inv`.** Under the null hypothesis:
`(η + 2 H k♭ k♭ᵀ)⁻¹ = η⁻¹ - 2 H k kᵀ`, i.e. `g^{μν} = η^{μν} - 2 H k^μ k^ν`. -/
theorem kSchild_inv (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
    (kSchild η H k)⁻¹ = η⁻¹ - (2 * H) • vecMulVec k k :=
  Matrix.inv_eq_right_inv (kSchild_mul_linearInv η H k hη hdet hk)

omit [DecidableEq n] in
theorem trace_vecMulVec_field (u v : n → F) : (vecMulVec u v).trace = u ⬝ᵥ v := by
  simp [Matrix.trace, vecMulVec_apply, dotProduct]

/-- **The null hypothesis is necessary.** For `H ≠ 0` (and `2 ≠ 0` in `F`), the formula
`η⁻¹ - 2 H k kᵀ` is a right inverse of `g` if and only if `η(k,k) = 0`. -/
theorem kSchild_mul_linearInv_iff (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) (h2 : (2 : F) ≠ 0) (hH : H ≠ 0) :
    kSchild η H k * linearInv η H k = 1 ↔ IsNull η k := by
  constructor
  · intro h
    rw [kSchild_mul_linearInv_general η H k hη hdet] at h
    have h0 : ((2 * H) * (2 * H) * form η k k) • vecMulVec (lower η k) k = 0 := by
      have := congrArg (fun M => 1 - M) h
      simpa using this
    have ht := congrArg Matrix.trace h0
    rw [trace_smul, trace_vecMulVec_field, lower_dot_self, Matrix.trace_zero, smul_eq_mul] at ht
    have hc : (2 * H) ≠ 0 := mul_ne_zero h2 hH
    have hcc : (2 * H) * (2 * H) ≠ 0 := mul_ne_zero hc hc
    have : form η k k * form η k k = 0 := by
      have e : (2 * H) * (2 * H) * form η k k * form η k k
          = ((2 * H) * (2 * H)) * (form η k k * form η k k) := by ring
      rw [e] at ht
      exact (mul_eq_zero.mp ht).resolve_left hcc
    exact mul_self_eq_zero.mp this
  · exact kSchild_mul_linearInv η H k hη hdet

/-- **Index raising agrees: `g⁻¹ k♭ = k`.** With `k_μ = (η k)_μ` and the null hypothesis,
raising the covector `k♭` with the Kerr-Schild inverse gives back the SAME vector `k^μ`
that raising it with `η⁻¹` gives. -/
theorem raise_kSchild_lower (η : Matrix n n F) (H : F) (k : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) (hk : IsNull η k) :
    raise (kSchild η H k) (lower η k) = k := by
  unfold raise
  rw [kSchild_inv η H k hη hdet hk, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
    vecMulVec_mulVec_field, smul_smul]
  have h : k ⬝ᵥ lower η k = 0 := hk
  have h' : lower η k = η *ᵥ k := rfl
  rw [h, h', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul η hdet, Matrix.one_mulVec]
  simp

/-- The same statement for `η`: `η⁻¹ k♭ = k`. -/
theorem raise_lower (η : Matrix n n F) (hdet : IsUnit η.det) (v : n → F) :
    raise η (lower η v) = v := by
  unfold raise lower
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul η hdet, Matrix.one_mulVec]

end KerrSchild
