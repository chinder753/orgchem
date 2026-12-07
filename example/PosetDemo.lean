import Orgchem

namespace PosetDemo

open Orgchem.QualitativeOrder
open Orgchem.QualitativeOrder.Carbocation

-- 1. Unconditional qualitative trends verified by `decide`
example : primaryCation.lt tertiaryCation := primary_lt_tertiary
example : secondaryCation.lt secondaryAllylicCation := secondary_lt_secondaryAllylic

-- 2. Honest incomparability when hyperconjugation (3°) competes with π-resonance (1° allylic)
example : Incomparable tertiaryCation primaryAllylicCation :=
  tertiary_incomparable_primaryAllylic

example : compareCarbocations tertiaryCation primaryAllylicCation = .incomparable := by decide

-- 3. Order-theoretic soundness & completeness across EVERY monotone energy landscape
def toyEnergy (c : Carbocation) : Int :=
  -(10 * (c.degree : Int) + 15 * (c.resonanceCount : Int))

theorem toyEnergy_monotone : IsMonotoneEnergy toyEnergy := by
  intro x y h
  unfold toyEnergy
  have h1 : x.degree ≤ y.degree := h.1
  have h2 : x.resonanceCount ≤ y.resonanceCount := h.2
  omega

theorem tertiary_more_stable_than_primary_in_toyEnergy :
    toyEnergy tertiaryCation ≤ toyEnergy primaryCation :=
  (le_iff_forall_monotone_energy.mp primary_lt_tertiary.1) toyEnergy toyEnergy_monotone

-- 4. Separating witness theorem: an incomparable pair admits monotone energies with opposite rankings
theorem tertiary_vs_primaryAllylic_can_reverse :
    ∃ E₁ E₂ : Carbocation → Int,
      IsMonotoneEnergy E₁ ∧ IsMonotoneEnergy E₂ ∧
      E₁ primaryAllylicCation < E₁ tertiaryCation ∧
      E₂ tertiaryCation < E₂ primaryAllylicCation :=
  incomparable_witness_reversal tertiary_incomparable_primaryAllylic

end PosetDemo
