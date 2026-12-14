/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Axiom audit for every theorem and definition in the namespace `KerrSchild`.
Run: lake env lean VerifyAxioms.lean   (fails, via logError, if any check fails).

Checks:
1. every theorem / definition of the package uses only the standard axioms
   `propext`, `Classical.choice`, `Quot.sound` (in particular no placeholder axiom);
2. no theorem has type `True` (no vacuous statement);
3. nullness gate: every theorem in `nullGated` has a hypothesis of type `IsNull η k`
   (`η(k,k) = 0`), i.e. nullness is an explicit hypothesis of those statements and the
   statements are genuine implications.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import Lean
import KerrSchild

open Lean Elab Command

/-- Allowed axioms: the three standard ones. -/
def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Theorems that assume nullness of `k`: each must carry an explicit `IsNull η k` hypothesis. -/
def nullGated : List Name :=
  [`KerrSchild.kSchild_mulVec_self_of_null, `KerrSchild.kSchild_isNull, `KerrSchild.double_null,
   `KerrSchild.kSchild_mul_linearInv, `KerrSchild.linearInv_mul_kSchild,
   `KerrSchild.kSchild_det_isUnit, `KerrSchild.kSchild_inv, `KerrSchild.raise_kSchild_lower,
   `KerrSchild.det_kSchild, `KerrSchild.lower_kSchild_self, `KerrSchild.raise_lower_kSchild,
   `KerrSchild.lower_raise_kSchild, `KerrSchild.raise_kSchild,
   `KerrSchild.minkowski_double_null, `KerrSchild.minkowski_kSchild_inv,
   `KerrSchild.minkowski_kSchild_det]

/-- Kind of a user-facing package declaration (structure projections, auxiliary recursors,
matchers and equation lemmas are skipped; their axioms are covered by the declarations that
use them). -/
def packageKind (env : Environment) (n : Name) : Option String :=
  if !(`KerrSchild).isPrefixOf n || n.isInternal || n.isInternalDetail then none
  else if isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n then none
  else if Lean.Meta.isMatcherCore env n then none
  else if (n.toString.splitOn "noConfusionType").length > 1 then none
  else
    let last := match n with | .str _ s => s | _ => ""
    if (last.startsWith "eq_" && (last.drop 3).all Char.isDigit) || last == "eq_def" || last == "mk" || last == "injEq" ||
        last == "inj" || last == "sizeOf_spec" || last == "rec" || last == "casesOn" then none
    else match env.find? n with
      | some (.thmInfo _) => some "theorem"
      | some (.defnInfo _) => some "def"
      | some (.inductInfo _) => some "structure"
      | _ => none

elab "#verify_axioms" : command => do
  let env ← getEnv
  let mut failed : Nat := 0
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let names := ((env.constants.toList.map (·.1)).filterMap
    (fun n => (packageKind env n).map (n, ·))).toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let forbidden : List Expr := [mkConst `True]
  for (n, kind) in names do
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    if kind == "theorem" then nThm := nThm + 1 else nDef := nDef + 1
    if !bad.isEmpty then
      logError m!"[FAIL] {n} ({kind}): non-standard axioms {bad.toList}"
      failed := failed + 1
      continue
    if kind == "theorem" then
      if let some ci := env.find? n then
        if forbidden.any (· == ci.type) then
          logError m!"[FAIL] {n} (theorem): has type True"
          failed := failed + 1
          continue
    logInfo (s!"[PASS] {n} ({kind})  axioms: {axs.toList}" : String)
  let mut nGated : Nat := 0
  for n in nullGated do
    match env.find? n with
    | none =>
      logError m!"[FAIL] {n}: nullness-gated theorem not found"
      failed := failed + 1
    | some ci =>
      let ok ← liftTermElabM <| Meta.forallTelescope ci.type fun xs _ => do
        let mut found := false
        for x in xs do
          let t ← Meta.inferType x
          if t.getAppFn.constName? == some `KerrSchild.IsNull then found := true
        return found
      if ok then
        nGated := nGated + 1
        logInfo (s!"[PASS] {n}: has an explicit IsNull hypothesis (nullness is assumed, not concluded)" : String)
      else
        logError m!"[FAIL] {n}: no IsNull hypothesis among its binders"
        failed := failed + 1
  if failed == 0 then
    logInfo m!"[PASS] all targets: standard axioms only ({nThm} theorems, {nDef} definitions/structures); no theorem has type True; {nGated} theorems carry an explicit IsNull hypothesis"
  else
    logError m!"[FAIL] {failed} target(s) failed"

#verify_axioms
