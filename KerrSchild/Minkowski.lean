/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

SPDX-License-Identifier: Apache-2.0

The concrete Minkowski metric `η = diag(-1, 1, 1, 1)` over `ℝ`, and the Kerr-Schild theorems
specialised to it.

Signature convention: `(-,+,+,+)`, index `0` is time.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import KerrSchild.Index

namespace KerrSchild

open Matrix

/-- The Minkowski metric `η = diag(-1, 1, 1, 1)` on `ℝ⁴`. -/
noncomputable def minkowski : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

/-- The Minkowski metric is symmetric. -/
theorem minkowski_isSymm : minkowski.IsSymm := by
  unfold minkowski
  exact Matrix.isSymm_diagonal _

/-- The Minkowski metric is its own inverse as a matrix: `η * η = 1`. -/
theorem minkowski_mul_self : minkowski * minkowski = 1 := by
  unfold minkowski
  have h : (fun i : Fin 4 => (![-1, 1, 1, 1] : Fin 4 → ℝ) i * (![-1, 1, 1, 1] : Fin 4 → ℝ) i)
      = fun _ => 1 := by
    funext i
    fin_cases i <;> simp
  rw [Matrix.diagonal_mul_diagonal, h]
  exact Matrix.diagonal_one

/-- `det η = -1`. -/
theorem minkowski_det : minkowski.det = -1 := by
  unfold minkowski
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  simp

/-- `det η` is a unit. -/
theorem minkowski_det_isUnit : IsUnit minkowski.det := by
  rw [minkowski_det]
  exact isUnit_one.neg

/-- `η⁻¹ = η`, stated with `Matrix.inv`. -/
theorem minkowski_inv : minkowski⁻¹ = minkowski :=
  Matrix.inv_eq_right_inv minkowski_mul_self

/-- The explicit quadratic form: `η(v,w) = -v₀w₀ + v₁w₁ + v₂w₂ + v₃w₃`. -/
theorem minkowski_form (v w : Fin 4 → ℝ) :
    form minkowski v w = -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  unfold form minkowski
  simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]

/-- Nullness for Minkowski: `-k₀² + k₁² + k₂² + k₃² = 0`. -/
theorem minkowski_isNull_iff (k : Fin 4 → ℝ) :
    IsNull minkowski k ↔ k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = k 0 ^ 2 := by
  unfold IsNull
  rw [minkowski_form]
  constructor <;> intro h <;> nlinarith [h]

/-- The null vector `k = (1, 1, 0, 0)` (a null direction of Minkowski space). -/
def nullExample : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- `(1, 1, 0, 0)` is `η`-null for the Minkowski metric. -/
theorem nullExample_isNull : IsNull minkowski nullExample := by
  rw [minkowski_isNull_iff]
  simp [nullExample]

/-- **Minkowski, double-null.** For every `H` and every Minkowski-null `k`:
`g(k,k) = η(k,k) = 0`. -/
theorem minkowski_double_null (H : ℝ) (k : Fin 4 → ℝ) (hk : IsNull minkowski k) :
    form (kSchild minkowski H k) k k = form minkowski k k ∧ form minkowski k k = 0 :=
  double_null minkowski H k hk

/-- **Minkowski, linear inverse:** `(η + 2 H k♭ k♭ᵀ)⁻¹ = η - 2 H k kᵀ` (here `η⁻¹ = η`). -/
theorem minkowski_kSchild_inv (H : ℝ) (k : Fin 4 → ℝ) (hk : IsNull minkowski k) :
    (kSchild minkowski H k)⁻¹ = minkowski - (2 * H) • vecMulVec k k := by
  rw [kSchild_inv minkowski H k minkowski_isSymm minkowski_det_isUnit hk, minkowski_inv]

/-- **Minkowski, determinant:** `det g = det η = -1`. -/
theorem minkowski_kSchild_det (H : ℝ) (k : Fin 4 → ℝ) (hk : IsNull minkowski k) :
    (kSchild minkowski H k).det = -1 := by
  rw [det_kSchild minkowski H k minkowski_det_isUnit hk, minkowski_det]

end KerrSchild
