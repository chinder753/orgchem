namespace Orgchem
namespace ProtectingGroups

/-- Functional groups and protected motifs tracked by the synthesis route auditor. -/
inductive FunctionalGroup where
  | hydroxyl
  | aldehyde
  | ketone
  | ester
  | alkene
  | tbsEther
  | bnEther
  | acetal
  deriving DecidableEq, Repr

/-- Common synthetic reagents (protecting/deprotecting agents, oxidants, reductants, nucleophiles). -/
inductive Reagent where
  | meMgBr
  | naBH4
  | liAlH4
  | pcc
  | tbaf
  | h2PdC
  | aqAcid
  | tbsCl
  | bnBrNaH
  deriving DecidableEq, Repr

/-- Compatibility verdict for exposing a `FunctionalGroup` to a `Reagent`. -/
inductive Compatibility where
  | compatible
  | intendedTarget
  | sideReaction (reason : String)
  deriving DecidableEq, Repr

/-- Orthogonality & chemoselectivity matrix (`Reagent × FunctionalGroup → Compatibility`). -/
def reagentCompat : Reagent → FunctionalGroup → Compatibility
  | .tbsCl, .hydroxyl => .intendedTarget
  | .tbsCl, _ => .compatible
  | .bnBrNaH, .hydroxyl => .intendedTarget
  | .bnBrNaH, .aldehyde => .sideReaction "enolization/aldol under NaH"
  | .bnBrNaH, .ketone => .sideReaction "enolization under NaH"
  | .bnBrNaH, _ => .compatible
  | .tbaf, .tbsEther => .intendedTarget
  | .tbaf, _ => .compatible
  | .h2PdC, .bnEther => .intendedTarget
  | .h2PdC, .alkene => .sideReaction "unintended alkene hydrogenation"
  | .h2PdC, _ => .compatible
  | .aqAcid, .acetal => .intendedTarget
  | .aqAcid, .tbsEther => .sideReaction "acid-catalyzed silyl cleavage"
  | .aqAcid, _ => .compatible
  | .naBH4, .aldehyde => .intendedTarget
  | .naBH4, .ketone => .intendedTarget
  | .naBH4, _ => .compatible
  | .meMgBr, .aldehyde => .intendedTarget
  | .meMgBr, .ketone => .intendedTarget
  | .meMgBr, .ester => .sideReaction "double addition to ester"
  | .meMgBr, .hydroxyl => .sideReaction "acidic proton quenches Grignard"
  | .meMgBr, _ => .compatible
  | .liAlH4, .aldehyde => .intendedTarget
  | .liAlH4, .ketone => .intendedTarget
  | .liAlH4, .ester => .intendedTarget
  | .liAlH4, .hydroxyl => .sideReaction "acidic proton quenches LiAlH4"
  | .liAlH4, _ => .compatible
  | .pcc, .hydroxyl => .intendedTarget
  | .pcc, _ => .compatible

/-! ### Key Orthogonality & Chemoselectivity Theorems -/

theorem tbaf_orthogonal_to_bnEther :
    reagentCompat .tbaf .bnEther = .compatible := by decide

theorem h2PdC_orthogonal_to_tbsEther :
    reagentCompat .h2PdC .tbsEther = .compatible := by decide

theorem aqAcid_orthogonal_to_bnEther :
    reagentCompat .aqAcid .bnEther = .compatible := by decide

theorem naBH4_chemoselective_ketone_over_ester :
    reagentCompat .naBH4 .ketone = .intendedTarget ∧
    reagentCompat .naBH4 .ester = .compatible := by decide

/-! ### Multi-Step Synthesis Route Auditor -/

/-- Named reactive sites on a polyfunctional scaffold. -/
abbrev SynthesisState := List (String × FunctionalGroup)

/-- A planned synthetic transformation step targeting a named site. -/
structure SynthesisStep where
  reagent : Reagent
  targetSite : String
  resultGroup : FunctionalGroup
  deriving DecidableEq, Repr

def FunctionalGroup.label : FunctionalGroup → String
  | .hydroxyl => "hydroxyl"
  | .aldehyde => "aldehyde"
  | .ketone   => "ketone"
  | .ester    => "ester"
  | .alkene   => "alkene"
  | .tbsEther => "TBS ether"
  | .bnEther  => "Bn ether"
  | .acetal   => "acetal"

def Reagent.label : Reagent → String
  | .meMgBr  => "MeMgBr"
  | .naBH4   => "NaBH4"
  | .liAlH4  => "LiAlH4"
  | .pcc     => "PCC"
  | .tbaf    => "TBAF"
  | .h2PdC   => "H2/Pd-C"
  | .aqAcid  => "H3O+"
  | .tbsCl   => "TBSCl"
  | .bnBrNaH => "BnBr/NaH"

/-- Structured failure reason produced by the synthesis route auditor (fast to check via `decide`). -/
inductive AuditFailure where
  | missingTarget (stepNum : Nat) (site : String)
  | noReaction (stepNum : Nat) (reagent : Reagent) (site : String) (fg : FunctionalGroup)
  | targetSideReaction (stepNum : Nat) (reagent : Reagent) (site : String) (reason : String)
  | chemoselectivityConflict (stepNum : Nat) (reagent : Reagent) (site : String) (fg : FunctionalGroup)
  | offTargetSideReaction (stepNum : Nat) (site : String) (fg : FunctionalGroup) (reason : String)
  deriving DecidableEq, Repr

def AuditFailure.message : AuditFailure → String
  | .missingTarget n site =>
    s!"Step {n} failed: Target site '{site}' does not exist in scaffold."
  | .noReaction n r site fg =>
    s!"Step {n} failed: Reagent {r.label} has no effect on target '{site}' ({fg.label})."
  | .targetSideReaction n r site reason =>
    s!"Step {n} failed: Reagent {r.label} causes undesired side reaction at target '{site}': {reason}."
  | .chemoselectivityConflict n r site fg =>
    s!"Step {n} failed: Chemoselectivity conflict: {r.label} also reacts at off-target site '{site}' ({fg.label})."
  | .offTargetSideReaction n site fg reason =>
    s!"Step {n} failed: Protecting-group / chemoselectivity error at off-target site '{site}' ({fg.label}): {reason}."

private def checkOffTarget (stepNum : Nat) (r : Reagent) (targetSite : String) :
    SynthesisState → Except AuditFailure Unit
  | [] => .ok ()
  | (site, fg) :: rest =>
    if site == targetSite then
      checkOffTarget stepNum r targetSite rest
    else
      match reagentCompat r fg with
      | .compatible => checkOffTarget stepNum r targetSite rest
      | .intendedTarget =>
        .error (.chemoselectivityConflict stepNum r site fg)
      | .sideReaction reason =>
        .error (.offTargetSideReaction stepNum site fg reason)

/-- Audit and execute a single synthetic step on `st`, ensuring:
1. `step.targetSite` exists and is an `intendedTarget` for `step.reagent`;
2. Every other site in `st` is `compatible` with `step.reagent` (no off-target side reaction). -/
def auditStepAt (stepNum : Nat) (st : SynthesisState) (step : SynthesisStep) :
    Except AuditFailure SynthesisState :=
  match st.find? (fun (site, _) => site == step.targetSite) with
  | none =>
    .error (.missingTarget stepNum step.targetSite)
  | some (_, targetFG) =>
    match reagentCompat step.reagent targetFG with
    | .compatible =>
      .error (.noReaction stepNum step.reagent step.targetSite targetFG)
    | .sideReaction reason =>
      .error (.targetSideReaction stepNum step.reagent step.targetSite reason)
    | .intendedTarget =>
      match checkOffTarget stepNum step.reagent step.targetSite st with
      | .error err => .error err
      | .ok () =>
        .ok (st.map fun (site, fg) =>
          if site == step.targetSite then (site, step.resultGroup) else (site, fg))

def auditStep (st : SynthesisState) (step : SynthesisStep) : Except AuditFailure SynthesisState :=
  auditStepAt 1 st step

private def auditRouteAux (stepNum : Nat) (st : SynthesisState) :
    List SynthesisStep → Except AuditFailure SynthesisState
  | [] => .ok st
  | s :: rest =>
    match auditStepAt stepNum st s with
    | .ok st' => auditRouteAux (stepNum + 1) st' rest
    | .error err => .error err

/-- Audit a full multi-step synthesis route, returning the final state or the exact
structured failure reason. -/
def auditRoute (initial : SynthesisState) (steps : List SynthesisStep) :
    Except AuditFailure SynthesisState :=
  auditRouteAux 1 initial steps

private theorem checkOffTarget_ok_indep (n₁ n₂ : Nat) (r : Reagent) (targetSite : String)
    (st : SynthesisState) (h : checkOffTarget n₁ r targetSite st = .ok ()) :
    checkOffTarget n₂ r targetSite st = .ok () := by
  induction st with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨site, fg⟩
    simp only [checkOffTarget] at h ⊢
    split at h
    · next heq =>
      simp only [heq, ↓reduceIte]
      exact ih h
    · next heq =>
      simp only [heq] at ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hcmp : reagentCompat r fg <;> rw [hcmp] at h
      · exact ih h
      · contradiction
      · contradiction

theorem auditStepAt_ok_indep {n₁ n₂ : Nat} {st st' : SynthesisState} {step : SynthesisStep}
    (h : auditStepAt n₁ st step = .ok st') :
    auditStepAt n₂ st step = .ok st' := by
  unfold auditStepAt at h ⊢
  cases hfind : st.find? (fun (site, _) => site == step.targetSite)
  · rw [hfind] at h; contradiction
  · next p =>
    rcases p with ⟨site, targetFG⟩
    rw [hfind] at h
    dsimp only at h ⊢
    cases hcmp : reagentCompat step.reagent targetFG
    · rw [hcmp] at h; contradiction
    · rw [hcmp] at h
      dsimp only at h ⊢
      cases hoff : checkOffTarget n₁ step.reagent step.targetSite st
      · rw [hoff] at h; contradiction
      · next u =>
        cases u
        rw [hoff] at h
        rw [checkOffTarget_ok_indep n₁ n₂ step.reagent step.targetSite st hoff]
        exact h
    · rw [hcmp] at h; contradiction

private theorem auditRouteAux_append (n : Nat) (st₁ st₂ : SynthesisState)
    (p₁ p₂ : List SynthesisStep) (h₁ : auditRouteAux n st₁ p₁ = .ok st₂) :
    auditRouteAux n st₁ (p₁ ++ p₂) = auditRouteAux (n + p₁.length) st₂ p₂ := by
  induction p₁ generalizing n st₁ with
  | nil =>
    simp only [auditRouteAux, Except.ok.injEq] at h₁
    subst h₁
    simp [Nat.add_zero]
  | cons s rest ih =>
    simp only [List.cons_append, auditRouteAux, List.length_cons] at h₁ ⊢
    cases hs : auditStepAt n st₁ s with
    | error err => rw [hs] at h₁; contradiction
    | ok stMid =>
      rw [hs] at h₁
      dsimp only at h₁ ⊢
      have ih' := ih (n + 1) stMid h₁
      have hlen : n + 1 + rest.length = n + (rest.length + 1) := by omega
      rw [hlen] at ih'
      exact ih'

theorem auditRoute_snoc {st₀ st₁ st₂ : SynthesisState} {p : List SynthesisStep}
    {s : SynthesisStep}
    (h₁ : auditRoute st₀ p = .ok st₁)
    (h₂ : auditStep st₁ s = .ok st₂) :
    auditRoute st₀ (p ++ [s]) = .ok st₂ := by
  unfold auditRoute at h₁ ⊢
  rw [auditRouteAux_append 1 st₀ st₁ p [s] h₁]
  unfold auditRouteAux
  unfold auditStep at h₂
  rw [auditStepAt_ok_indep (n₂ := 1 + p.length) h₂]
  rfl

instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error e₁, .error e₂ =>
    if h : e₁ = e₂ then isTrue (by subst h; rfl)
    else isFalse (fun h' => by injection h' with h''; exact h h'')
  | .ok a₁, .ok a₂ =>
    if h : a₁ = a₂ then isTrue (by subst h; rfl)
    else isFalse (fun h' => by injection h' with h''; exact h h'')
  | .error _, .ok _ => isFalse (fun h => by cases h)
  | .ok _, .error _ => isFalse (fun h => by cases h)

end ProtectingGroups
end Orgchem
