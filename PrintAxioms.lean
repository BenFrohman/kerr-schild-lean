/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Independent double-check of `VerifyAxioms.lean`: the built-in `#print axioms` command is run
explicitly on every theorem of the package (46 theorems).
Run: lake env lean PrintAxioms.lean

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import KerrSchild

#print axioms KerrSchild.vecMulVec_mulVec_field
#print axioms KerrSchild.smul_vecMulVec_field
#print axioms KerrSchild.kSchild_mulVec
#print axioms KerrSchild.lower_dotProduct_self
#print axioms KerrSchild.kSchild_mulVec_self
#print axioms KerrSchild.form_kSchild_self
#print axioms KerrSchild.kSchild_isNull
#print axioms KerrSchild.double_null
#print axioms KerrSchild.kSchild_mulVec_self_of_null
#print axioms KerrSchild.kSchild_isSymm
#print axioms KerrSchild.det_kSchild_general
#print axioms KerrSchild.det_kSchild
#print axioms KerrSchild.lower_raise
#print axioms KerrSchild.lower_dotProduct
#print axioms KerrSchild.form_comm
#print axioms KerrSchild.form_kSchild
#print axioms KerrSchild.lower_kSchild_self
#print axioms KerrSchild.raise_lower_kSchild
#print axioms KerrSchild.lower_raise_kSchild
#print axioms KerrSchild.raise_kSchild
#print axioms KerrSchild.form_linearInv_aux
#print axioms KerrSchild.form_linearInv
#print axioms KerrSchild.mul_vecMulVec_field
#print axioms KerrSchild.vecMulVec_mul_field
#print axioms KerrSchild.lower_vecMul_inv
#print axioms KerrSchild.lower_dot_self
#print axioms KerrSchild.kSchild_mul_linearInv_general
#print axioms KerrSchild.kSchild_mul_linearInv
#print axioms KerrSchild.linearInv_mul_kSchild
#print axioms KerrSchild.kSchild_det_isUnit
#print axioms KerrSchild.kSchild_inv
#print axioms KerrSchild.trace_vecMulVec_field
#print axioms KerrSchild.kSchild_mul_linearInv_iff
#print axioms KerrSchild.raise_kSchild_lower
#print axioms KerrSchild.raise_lower
#print axioms KerrSchild.minkowski_isSymm
#print axioms KerrSchild.minkowski_mul_self
#print axioms KerrSchild.minkowski_det
#print axioms KerrSchild.minkowski_det_isUnit
#print axioms KerrSchild.minkowski_inv
#print axioms KerrSchild.minkowski_form
#print axioms KerrSchild.minkowski_isNull_iff
#print axioms KerrSchild.nullExample_isNull
#print axioms KerrSchild.minkowski_double_null
#print axioms KerrSchild.minkowski_kSchild_inv
#print axioms KerrSchild.minkowski_kSchild_det
