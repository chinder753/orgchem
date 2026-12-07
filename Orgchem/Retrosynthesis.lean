import Orgchem.ProtectingGroups

namespace Orgchem
namespace Retrosynthesis

open ProtectingGroups

/-- Generate chemically plausible single-step transformations from the current `SynthesisState`. -/
def candidateSteps (st : SynthesisState) : List SynthesisStep :=
  st.flatMap fun (site, fg) =>
    match fg with
    | .hydroxyl =>
      [ { reagent := .tbsCl, targetSite := site, resultGroup := .tbsEther }
      , { reagent := .bnBrNaH, targetSite := site, resultGroup := .bnEther }
      , { reagent := .pcc, targetSite := site, resultGroup := .aldehyde }
      ]
    | .ketone =>
      [ { reagent := .naBH4, targetSite := site, resultGroup := .hydroxyl }
      , { reagent := .meMgBr, targetSite := site, resultGroup := .hydroxyl }
      ]
    | .aldehyde =>
      [ { reagent := .naBH4, targetSite := site, resultGroup := .hydroxyl }
      , { reagent := .meMgBr, targetSite := site, resultGroup := .hydroxyl }
      ]
    | .ester =>
      [ { reagent := .liAlH4, targetSite := site, resultGroup := .hydroxyl } ]
    | .tbsEther =>
      [ { reagent := .tbaf, targetSite := site, resultGroup := .hydroxyl } ]
    | .bnEther =>
      [ { reagent := .h2PdC, targetSite := site, resultGroup := .hydroxyl } ]
    | .acetal =>
      [ { reagent := .aqAcid, targetSite := site, resultGroup := .aldehyde } ]
    | .alkene => []

private def bfsAux (target : SynthesisState) (maxDepth : Nat) :
    Nat → List (SynthesisState × List SynthesisStep) → List SynthesisState →
    Option (List SynthesisStep)
  | 0, _, _ => none
  | _, [], _ => none
  | fuel + 1, (st, revPath) :: queue, visited =>
    if st == target then
      some revPath.reverse
    else
      let nextNodes : List (SynthesisState × List SynthesisStep) :=
        if revPath.length < maxDepth then
          (candidateSteps st).filterMap fun step =>
            match auditStep st step with
            | .error _ => none
            | .ok st' =>
              if visited.contains st' then none
              else some (st', step :: revPath)
        else []
      let newVisited := nextNodes.map (·.1) ++ visited
      bfsAux target maxDepth fuel (queue ++ nextNodes) newVisited

/-- Breadth-first search for the shortest valid protecting-group-compatible route
converting `initial` to `target` within `maxDepth` steps (kernel-reducible). -/
def planSynthesisRoute (initial target : SynthesisState) (maxDepth : Nat := 5) :
    Option (List SynthesisStep) :=
  let fuel := 4 ^ (maxDepth + 2)
  bfsAux target maxDepth fuel [(initial, [])] [initial]

private theorem bfsAux_sound (initial target : SynthesisState) (maxDepth : Nat) :
    ∀ (fuel : Nat) (queue : List (SynthesisState × List SynthesisStep))
      (visited : List SynthesisState) (steps : List SynthesisStep),
      (∀ st revPath, (st, revPath) ∈ queue → auditRoute initial revPath.reverse = .ok st) →
      bfsAux target maxDepth fuel queue visited = some steps →
      auditRoute initial steps = .ok target := by
  intro fuel
  induction fuel with
  | zero =>
    intro queue visited steps _ h
    simp [bfsAux] at h
  | succ fuel ih =>
    intro queue visited steps hInv h
    cases queue with
    | nil => simp [bfsAux] at h
    | cons hd tl =>
      rcases hd with ⟨st, revPath⟩
      unfold bfsAux at h
      dsimp only at h
      split at h
      · next hEq =>
        have hst : st = target := eq_of_beq hEq
        simp only [Option.some.injEq] at h
        subst h
        subst hst
        exact hInv st revPath (by simp)
      · apply ih _ _ steps _ h
        intro st' revPath' hMem
        rw [List.mem_append] at hMem
        cases hMem with
        | inl hTl =>
          exact hInv st' revPath' (List.mem_cons_of_mem _ hTl)
        | inr hNext =>
          by_cases hlen : revPath.length < maxDepth
          · simp only [hlen, ↓reduceIte] at hNext
            rw [List.mem_filterMap] at hNext
            rcases hNext with ⟨step, _, hStep⟩
            split at hStep
            · contradiction
            · next stNext hAudit =>
              split at hStep
              · contradiction
              · simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨rfl, rfl⟩
                rw [List.reverse_cons]
                exact auditRoute_snoc (hInv st revPath (by simp)) hAudit
          · simp only [hlen, ↓reduceIte, List.not_mem_nil] at hNext

/-- **Planner Soundness Theorem**:
Any synthesis route returned by `planSynthesisRoute` is guaranteed to pass
the formal `auditRoute` verifier and reach `target` (proved directly from the BFS queue invariant). -/
theorem planSynthesisRoute_sound {initial target : SynthesisState} {maxDepth : Nat}
    {steps : List SynthesisStep}
    (h : planSynthesisRoute initial target maxDepth = some steps) :
    auditRoute initial steps = .ok target := by
  unfold planSynthesisRoute at h
  apply bfsAux_sound initial target maxDepth (4 ^ (maxDepth + 2)) [(initial, [])] [initial] steps _ h
  intro st revPath hMem
  simp only [List.mem_singleton, Prod.mk.injEq] at hMem
  rcases hMem with ⟨rfl, rfl⟩
  rfl

end Retrosynthesis
end Orgchem
