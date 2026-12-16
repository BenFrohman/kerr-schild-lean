/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import KerrSchild

/-!
# Truth Gate: the semantics lock for paper/kerr-schild-preprint.tex

Each lock entry <id> has paper_claim_<id>, an independent transcription written in Mathlib vocabulary only
(matrices, mulVec, dotProduct, vecMulVec, det, inverse): the Kerr-Schild matrix, the lowered covector, the
quadratic form and the candidate inverse are all written out and never refer to the development's constants
(kSchild, linearInv, lower, raise, form, IsNull, minkowski). Its doc comment carries the verbatim quote from the
paper, the paper path and its sha256. formal_claim_<id> is the type of the Lean theorem. intended_correspondence_<id>
is proved in both directions by unfolding the development's definitions (never Iff.rfl). The public theorem
<id>_locked is obtained only as (intended_correspondence_<id>).mp of the Lean theorem.

Scope: this locks the paper's principal statements (18 entries): the general identities with no nullness, the
double-null property, the exact linear inverse and necessity of nullness, determinant, index raising, and the
Minkowski instance. The remaining theorems of the axiom table are helper lemmas used by these, certified by CI.
Every nullness, symmetry and invertibility hypothesis is explicit in both sides. Nothing here concerns curvature,
vacuum or any spacetime.

Approval: all entries are approved under the standing rule of 2026-12-15 (recorded in truth-gate.lock.json, field
approval), after checking the paper against the proven Lean statements.
-/

namespace KerrSchildTruthGate

open Matrix

-- BEGIN PAPER TRANSCRIPTION

/-- With no hypothesis at all: g k = (1 + 2 H q) (eta k), where q = k^T eta k.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "For every `k` (no nullness assumed): `g k = (1 + 2 H η(k,k)) η k`." -/
def paper_claim_mulVec_self : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)) *ᵥ k = (1 + 2 * H * (k ⬝ᵥ (η *ᵥ k))) • (η *ᵥ k)

/-- With no hypothesis at all: g(k,k) = q (1 + 2 H q).
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "For every `k` (no nullness assumed): `g(k,k) = η(k,k) (1 + 2 H η(k,k))`." -/
def paper_claim_form_self : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    k ⬝ᵥ ((η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)) *ᵥ k) = (k ⬝ᵥ (η *ᵥ k)) * (1 + 2 * H * (k ⬝ᵥ (η *ᵥ k)))

/-- Determinant without a nullness hypothesis: det g = det eta (1 + 2 H q), for eta with unit determinant.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Determinant, no nullness assumed:** `det g = det η · (1 + 2 H η(k,k))`." -/
def paper_claim_det_general : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    IsUnit η.det → (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)).det = η.det * (1 + 2 * H * (k ⬝ᵥ (η *ᵥ k)))

/-- Exact product with the candidate inverse, no nullness: g (eta^-1 - 2 H k k^T) = 1 - 4 H^2 q kflat k^T.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "that is, $g\,(\eta^{-1}-2H\,kk^\top)=\mathbf 1-4H^2q\,k^\flat k^\top$." -/
def paper_claim_mul_linearInv_general : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det →
    (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)) * (η⁻¹ - (2 * H) • vecMulVec k k) = 1 - (4 * H ^ 2 * (k ⬝ᵥ (η *ᵥ k))) • vecMulVec (η *ᵥ k) k

/-- g is symmetric whenever eta is.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "The perturbation is symmetric when `η` is: `gᵀ = g`." -/
def paper_claim_isSymm : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)).IsSymm

/-- If k is eta-null then k is g-null.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Double-null (part 1).** If `k` is `η`-null, then `k` is `g`-null:" -/
def paper_claim_isNull : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    (k ⬝ᵥ (η *ᵥ k)) = 0 → k ⬝ᵥ ((η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)) *ᵥ k) = 0

/-- Double-null property: g(k,k) = eta(k,k) = 0 when k is eta-null.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Double-null (part 2).** If `k` is `η`-null, then `g(k,k) = η(k,k)`, and both vanish:" -/
def paper_claim_double_null : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    (k ⬝ᵥ (η *ᵥ k)) = 0 → k ⬝ᵥ ((η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)) *ᵥ k) = (k ⬝ᵥ (η *ᵥ k)) ∧ (k ⬝ᵥ (η *ᵥ k)) = 0

/-- If k is eta-null then g k = eta k.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "Under `η`-nullness, `g k = η k`: lowering `k` with `g` gives the same covector as with `η`." -/
def paper_claim_mulVec_self_of_null : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    (k ⬝ᵥ (η *ᵥ k)) = 0 → (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)) *ᵥ k = η *ᵥ k

/-- Right inverse: g (eta^-1 - 2 H k k^T) = 1 under nullness.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Linear inverse (right).** Under the null hypothesis `η(k,k) = 0`:" -/
def paper_claim_mul_linearInv : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → (k ⬝ᵥ (η *ᵥ k)) = 0 →
    (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)) * (η⁻¹ - (2 * H) • vecMulVec k k) = 1

/-- Left inverse: (eta^-1 - 2 H k k^T) g = 1 under nullness.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Linear inverse (left).** Under the null hypothesis:" -/
def paper_claim_linearInv_mul : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → (k ⬝ᵥ (η *ᵥ k)) = 0 →
    (η⁻¹ - (2 * H) • vecMulVec k k) * (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)) = 1

/-- The inverse of g is exactly eta^-1 - 2 H k k^T under nullness.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Linear inverse, stated with `Matrix.inv`.** Under the null hypothesis:" -/
def paper_claim_inv_exact : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → (k ⬝ᵥ (η *ᵥ k)) = 0 →
    (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k))⁻¹ = η⁻¹ - (2 * H) • vecMulVec k k

/-- det g = det eta when k is eta-null.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**`det g = det η`.** Under the null hypothesis `η(k,k) = 0`, the Kerr-Schild metric has the" -/
def paper_claim_det_null : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    IsUnit η.det → (k ⬝ᵥ (η *ᵥ k)) = 0 → (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)).det = η.det

/-- Nullness is necessary for the linear inverse (when 2 is nonzero and H is nonzero).
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**The null hypothesis is necessary.** For `H ≠ 0` (and `2 ≠ 0` in `F`), the formula" -/
def paper_claim_necessity : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → (2 : F) ≠ 0 → H ≠ 0 →
    ((η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k)) * (η⁻¹ - (2 * H) • vecMulVec k k) = 1 ↔ (k ⬝ᵥ (η *ᵥ k)) = 0)

/-- Raising an index with g: g^-1 alpha = eta^-1 alpha - 2 H (k . alpha) k.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Raising an arbitrary covector with `g⁻¹`:** `g^{μν} α_ν = η^{μν} α_ν - 2 H k^μ (k^ν α_ν)`." -/
def paper_claim_raise_kSchild : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → (k ⬝ᵥ (η *ᵥ k)) = 0 → ∀ α : n → F,
    (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k))⁻¹ *ᵥ α = η⁻¹ *ᵥ α - (2 * H * (k ⬝ᵥ α)) • k

/-- Raising the covector kflat with g^-1 gives back k.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Index raising agrees: `g⁻¹ k♭ = k`.** With `k_μ = (η k)_μ` and the null hypothesis," -/
def paper_claim_raise_kSchild_lower : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → (k ⬝ᵥ (η *ᵥ k)) = 0 →
    (η + (2 * H) • vecMulVec (η *ᵥ k) (η *ᵥ k))⁻¹ *ᵥ (η *ᵥ k) = k

/-- Minkowski instance: g^-1 = eta_M - 2 H k k^T for eta_M-null k (eta_M is its own inverse).
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Minkowski, linear inverse:** `(η + 2 H k♭ k♭ᵀ)⁻¹ = η - 2 H k kᵀ` (here `η⁻¹ = η`)." -/
def paper_claim_mink_inv : Prop :=
  ∀ (H : ℝ) (k : Fin 4 → ℝ),
    k ⬝ᵥ (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] *ᵥ k) = 0 →
    (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] + (2 * H) • vecMulVec (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] *ᵥ k) (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] *ᵥ k))⁻¹
      = Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] - (2 * H) • vecMulVec k k

/-- Minkowski instance: det g = -1 for eta_M-null k.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "**Minkowski, determinant:** `det g = det η = -1`." -/
def paper_claim_mink_det : Prop :=
  ∀ (H : ℝ) (k : Fin 4 → ℝ),
    k ⬝ᵥ (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] *ᵥ k) = 0 →
    (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] + (2 * H) • vecMulVec (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] *ᵥ k) (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] *ᵥ k)).det = -1

/-- Minkowski null vectors: k is eta_M-null exactly when k1^2 + k2^2 + k3^2 = k0^2.
@paper: paper/kerr-schild-preprint.tex
@sha256: d9cebb523f69d7ecc899a53d7fce18ab979a4b9dbd290cf69d16b64f610c6b16
@quote: "Nullness for Minkowski: `-k₀² + k₁² + k₂² + k₃² = 0`." -/
def paper_claim_mink_null : Prop :=
  ∀ k : Fin 4 → ℝ,
    k ⬝ᵥ (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] *ᵥ k) = 0 ↔ k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = k 0 ^ 2

-- END PAPER TRANSCRIPTION

open KerrSchild

/-- Statement of the Lean theorem `KerrSchild.kSchild_mulVec_self`. -/
def formal_claim_mulVec_self : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    kSchild η H k *ᵥ k = (1 + 2 * H * form η k k) • lower η k

theorem intended_correspondence_mulVec_self : formal_claim_mulVec_self ↔ paper_claim_mulVec_self := by
  constructor <;> intro h <;> simpa only [formal_claim_mulVec_self, paper_claim_mulVec_self, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem mulVec_self_locked : paper_claim_mulVec_self :=
  (intended_correspondence_mulVec_self).mp @KerrSchild.kSchild_mulVec_self

/-- Statement of the Lean theorem `KerrSchild.form_kSchild_self`. -/
def formal_claim_form_self : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    form (kSchild η H k) k k = form η k k * (1 + 2 * H * form η k k)

theorem intended_correspondence_form_self : formal_claim_form_self ↔ paper_claim_form_self := by
  constructor <;> intro h <;> simpa only [formal_claim_form_self, paper_claim_form_self, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem form_self_locked : paper_claim_form_self :=
  (intended_correspondence_form_self).mp @KerrSchild.form_kSchild_self

/-- Statement of the Lean theorem `KerrSchild.det_kSchild_general`. -/
def formal_claim_det_general : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    IsUnit η.det → (kSchild η H k).det = η.det * (1 + 2 * H * form η k k)

theorem intended_correspondence_det_general : formal_claim_det_general ↔ paper_claim_det_general := by
  constructor <;> intro h <;> simpa only [formal_claim_det_general, paper_claim_det_general, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem det_general_locked : paper_claim_det_general :=
  (intended_correspondence_det_general).mp @KerrSchild.det_kSchild_general

/-- Statement of the Lean theorem `KerrSchild.kSchild_mul_linearInv_general`. -/
def formal_claim_mul_linearInv_general : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det →
    kSchild η H k * linearInv η H k = 1 - ((2 * H) * (2 * H) * form η k k) • vecMulVec (lower η k) k

theorem intended_correspondence_mul_linearInv_general : formal_claim_mul_linearInv_general ↔ paper_claim_mul_linearInv_general := by
  unfold formal_claim_mul_linearInv_general paper_claim_mul_linearInv_general
  constructor
  · intro h n _ _ F _ η H k hη hdet
    have e : (4 : F) * H ^ 2 = (2 * H) * (2 * H) := by ring
    have h' := h n F η H k hη hdet
    simp only [KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv] at h' ⊢
    rw [e]
    exact h'
  · intro h n _ _ F _ η H k hη hdet
    have e : (4 : F) * H ^ 2 = (2 * H) * (2 * H) := by ring
    have h' := h n F η H k hη hdet
    simp only [KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv] at h' ⊢
    rw [e] at h'
    exact h'

theorem mul_linearInv_general_locked : paper_claim_mul_linearInv_general :=
  (intended_correspondence_mul_linearInv_general).mp @KerrSchild.kSchild_mul_linearInv_general

/-- Statement of the Lean theorem `KerrSchild.kSchild_isSymm`. -/
def formal_claim_isSymm : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → (kSchild η H k).IsSymm

theorem intended_correspondence_isSymm : formal_claim_isSymm ↔ paper_claim_isSymm := by
  constructor <;> intro h <;> simpa only [formal_claim_isSymm, paper_claim_isSymm, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem isSymm_locked : paper_claim_isSymm :=
  (intended_correspondence_isSymm).mp @KerrSchild.kSchild_isSymm

/-- Statement of the Lean theorem `KerrSchild.kSchild_isNull`. -/
def formal_claim_isNull : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    IsNull η k → IsNull (kSchild η H k) k

theorem intended_correspondence_isNull : formal_claim_isNull ↔ paper_claim_isNull := by
  constructor <;> intro h <;> simpa only [formal_claim_isNull, paper_claim_isNull, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem isNull_locked : paper_claim_isNull :=
  (intended_correspondence_isNull).mp @KerrSchild.kSchild_isNull

/-- Statement of the Lean theorem `KerrSchild.double_null`. -/
def formal_claim_double_null : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    IsNull η k → form (kSchild η H k) k k = form η k k ∧ form η k k = 0

theorem intended_correspondence_double_null : formal_claim_double_null ↔ paper_claim_double_null := by
  constructor <;> intro h <;> simpa only [formal_claim_double_null, paper_claim_double_null, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem double_null_locked : paper_claim_double_null :=
  (intended_correspondence_double_null).mp @KerrSchild.double_null

/-- Statement of the Lean theorem `KerrSchild.kSchild_mulVec_self_of_null`. -/
def formal_claim_mulVec_self_of_null : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    IsNull η k → kSchild η H k *ᵥ k = η *ᵥ k

theorem intended_correspondence_mulVec_self_of_null : formal_claim_mulVec_self_of_null ↔ paper_claim_mulVec_self_of_null := by
  constructor <;> intro h <;> simpa only [formal_claim_mulVec_self_of_null, paper_claim_mulVec_self_of_null, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem mulVec_self_of_null_locked : paper_claim_mulVec_self_of_null :=
  (intended_correspondence_mulVec_self_of_null).mp @KerrSchild.kSchild_mulVec_self_of_null

/-- Statement of the Lean theorem `KerrSchild.kSchild_mul_linearInv`. -/
def formal_claim_mul_linearInv : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → IsNull η k →
    kSchild η H k * linearInv η H k = 1

theorem intended_correspondence_mul_linearInv : formal_claim_mul_linearInv ↔ paper_claim_mul_linearInv := by
  constructor <;> intro h <;> simpa only [formal_claim_mul_linearInv, paper_claim_mul_linearInv, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem mul_linearInv_locked : paper_claim_mul_linearInv :=
  (intended_correspondence_mul_linearInv).mp @KerrSchild.kSchild_mul_linearInv

/-- Statement of the Lean theorem `KerrSchild.linearInv_mul_kSchild`. -/
def formal_claim_linearInv_mul : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → IsNull η k →
    linearInv η H k * kSchild η H k = 1

theorem intended_correspondence_linearInv_mul : formal_claim_linearInv_mul ↔ paper_claim_linearInv_mul := by
  constructor <;> intro h <;> simpa only [formal_claim_linearInv_mul, paper_claim_linearInv_mul, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem linearInv_mul_locked : paper_claim_linearInv_mul :=
  (intended_correspondence_linearInv_mul).mp @KerrSchild.linearInv_mul_kSchild

/-- Statement of the Lean theorem `KerrSchild.kSchild_inv`. -/
def formal_claim_inv_exact : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → IsNull η k →
    (kSchild η H k)⁻¹ = η⁻¹ - (2 * H) • vecMulVec k k

theorem intended_correspondence_inv_exact : formal_claim_inv_exact ↔ paper_claim_inv_exact := by
  constructor <;> intro h <;> simpa only [formal_claim_inv_exact, paper_claim_inv_exact, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem inv_exact_locked : paper_claim_inv_exact :=
  (intended_correspondence_inv_exact).mp @KerrSchild.kSchild_inv

/-- Statement of the Lean theorem `KerrSchild.det_kSchild`. -/
def formal_claim_det_null : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    IsUnit η.det → IsNull η k → (kSchild η H k).det = η.det

theorem intended_correspondence_det_null : formal_claim_det_null ↔ paper_claim_det_null := by
  constructor <;> intro h <;> simpa only [formal_claim_det_null, paper_claim_det_null, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem det_null_locked : paper_claim_det_null :=
  (intended_correspondence_det_null).mp @KerrSchild.det_kSchild

/-- Statement of the Lean theorem `KerrSchild.kSchild_mul_linearInv_iff`. -/
def formal_claim_necessity : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → (2 : F) ≠ 0 → H ≠ 0 →
    (kSchild η H k * linearInv η H k = 1 ↔ IsNull η k)

theorem intended_correspondence_necessity : formal_claim_necessity ↔ paper_claim_necessity := by
  constructor <;> intro h <;> simpa only [formal_claim_necessity, paper_claim_necessity, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem necessity_locked : paper_claim_necessity :=
  (intended_correspondence_necessity).mp @KerrSchild.kSchild_mul_linearInv_iff

/-- Statement of the Lean theorem `KerrSchild.raise_kSchild`. -/
def formal_claim_raise_kSchild : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → IsNull η k → ∀ α : n → F,
    raise (kSchild η H k) α = raise η α - (2 * H * (k ⬝ᵥ α)) • k

theorem intended_correspondence_raise_kSchild : formal_claim_raise_kSchild ↔ paper_claim_raise_kSchild := by
  constructor <;> intro h <;> simpa only [formal_claim_raise_kSchild, paper_claim_raise_kSchild, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem raise_kSchild_locked : paper_claim_raise_kSchild :=
  (intended_correspondence_raise_kSchild).mp @KerrSchild.raise_kSchild

/-- Statement of the Lean theorem `KerrSchild.raise_kSchild_lower`. -/
def formal_claim_raise_kSchild_lower : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] (η : Matrix n n F) (H : F) (k : n → F),
    η.IsSymm → IsUnit η.det → IsNull η k →
    raise (kSchild η H k) (lower η k) = k

theorem intended_correspondence_raise_kSchild_lower : formal_claim_raise_kSchild_lower ↔ paper_claim_raise_kSchild_lower := by
  constructor <;> intro h <;> simpa only [formal_claim_raise_kSchild_lower, paper_claim_raise_kSchild_lower, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem raise_kSchild_lower_locked : paper_claim_raise_kSchild_lower :=
  (intended_correspondence_raise_kSchild_lower).mp @KerrSchild.raise_kSchild_lower

/-- Statement of the Lean theorem `KerrSchild.minkowski_kSchild_inv`. -/
def formal_claim_mink_inv : Prop :=
  ∀ (H : ℝ) (k : Fin 4 → ℝ), IsNull minkowski k →
    (kSchild minkowski H k)⁻¹ = minkowski - (2 * H) • vecMulVec k k

theorem intended_correspondence_mink_inv : formal_claim_mink_inv ↔ paper_claim_mink_inv := by
  unfold formal_claim_mink_inv paper_claim_mink_inv
  constructor
  · intro h H k hk
    exact h H k hk
  · intro h H k hk
    exact h H k hk

theorem mink_inv_locked : paper_claim_mink_inv :=
  (intended_correspondence_mink_inv).mp @KerrSchild.minkowski_kSchild_inv

/-- Statement of the Lean theorem `KerrSchild.minkowski_kSchild_det`. -/
def formal_claim_mink_det : Prop :=
  ∀ (H : ℝ) (k : Fin 4 → ℝ), IsNull minkowski k →
    (kSchild minkowski H k).det = -1

theorem intended_correspondence_mink_det : formal_claim_mink_det ↔ paper_claim_mink_det := by
  constructor <;> intro h <;> simpa only [formal_claim_mink_det, paper_claim_mink_det, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem mink_det_locked : paper_claim_mink_det :=
  (intended_correspondence_mink_det).mp @KerrSchild.minkowski_kSchild_det

/-- Statement of the Lean theorem `KerrSchild.minkowski_isNull_iff`. -/
def formal_claim_mink_null : Prop :=
  ∀ k : Fin 4 → ℝ, IsNull minkowski k ↔ k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = k 0 ^ 2

theorem intended_correspondence_mink_null : formal_claim_mink_null ↔ paper_claim_mink_null := by
  constructor <;> intro h <;> simpa only [formal_claim_mink_null, paper_claim_mink_null, KerrSchild.kSchild, KerrSchild.form, KerrSchild.lower, KerrSchild.linearInv, KerrSchild.raise, KerrSchild.IsNull, KerrSchild.minkowski] using h

theorem mink_null_locked : paper_claim_mink_null :=
  (intended_correspondence_mink_null).mp @KerrSchild.minkowski_isNull_iff

end KerrSchildTruthGate
