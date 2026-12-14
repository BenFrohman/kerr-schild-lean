/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

SPDX-License-Identifier: Apache-2.0

The determinant of the Kerr-Schild metric, by the matrix determinant lemma.

For ANY `H`, `k` and `η` with unit determinant (symmetry is not needed):
  `det g = det η * (1 + 2 H η(k,k))`.
Under the null hypothesis `η(k,k) = 0` this gives `det g = det η`.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import KerrSchild.Inverse

namespace KerrSchild

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- **Determinant, no nullness assumed:** `det g = det η · (1 + 2 H η(k,k))`. -/
theorem det_kSchild_general (η : Matrix n n F) (H : F) (k : n → F) (hdet : IsUnit η.det) :
    (kSchild η H k).det = η.det * (1 + 2 * H * form η k k) := by
  have e : kSchild η H k
      = η + replicateCol Unit ((2 * H) • lower η k) * replicateRow Unit (lower η k) := by
    unfold kSchild
    rw [← smul_vecMulVec, vecMulVec_eq (ι := Unit)]
  rw [e, det_add_replicateCol_mul_replicateRow hdet]
  congr 1
  have h : lower η k ⬝ᵥ (η⁻¹ *ᵥ ((2 * H) • lower η k)) = 2 * H * form η k k := by
    have h1 : η⁻¹ *ᵥ ((2 * H) • lower η k) = (2 * H) • k := by
      rw [mulVec_smul]
      have : η⁻¹ *ᵥ lower η k = k := raise_lower η hdet k
      rw [this]
    rw [h1, dotProduct_smul, lower_dotProduct_self, smul_eq_mul]
  have hm : replicateRow Unit (lower η k) * η⁻¹ * replicateCol Unit ((2 * H) • lower η k)
      = Matrix.of fun _ _ => lower η k ⬝ᵥ (η⁻¹ *ᵥ ((2 * H) • lower η k)) := by
    ext i j
    simp only [Matrix.mul_apply, replicateRow_apply, replicateCol_apply, Matrix.of_apply,
      mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hm, det_unique]
  simp [h]

/-- **`det g = det η`.** Under the null hypothesis `η(k,k) = 0`, the Kerr-Schild metric has the
same determinant as the background metric. -/
theorem det_kSchild (η : Matrix n n F) (H : F) (k : n → F) (hdet : IsUnit η.det)
    (hk : IsNull η k) : (kSchild η H k).det = η.det := by
  rw [det_kSchild_general η H k hdet]
  unfold IsNull at hk
  rw [hk]
  simp

end KerrSchild
