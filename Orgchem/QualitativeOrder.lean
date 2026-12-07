namespace Orgchem
namespace QualitativeOrder

/-- Qualitative structural descriptor of a carbocation:
- `degree`: substitution degree at the cationic carbon (`0`=methyl, `1`=primary, `2`=secondary, `3`=tertiary)
- `resonanceCount`: number of π-conjugation resonance contributors (`0`=saturated, `1`=allylic, `3`=benzylic, ...). -/
structure Carbocation where
  name : String
  degree : Nat
  resonanceCount : Nat
  deriving DecidableEq, Repr

namespace Carbocation

/-- Qualitative stability partial order: `a ≤ b` (`b` is at least as stable as `a`) iff
`b` has at least as much hyperconjugative substitution AND at least as much π-resonance. -/
def le (a b : Carbocation) : Prop :=
  a.degree ≤ b.degree ∧ a.resonanceCount ≤ b.resonanceCount

instance instDecidableLe (a b : Carbocation) : Decidable (a.le b) := by
  unfold le
  infer_instance

/-- Strict qualitative stability dominance: `a < b` iff `a.le b ∧ ¬ b.le a`. -/
def lt (a b : Carbocation) : Prop :=
  a.le b ∧ ¬ b.le a

instance instDecidableLt (a b : Carbocation) : Decidable (a.lt b) := by
  unfold lt
  infer_instance

/-- Conflicting qualitative factors (e.g., higher substitution vs. stronger resonance)
yield an honest incomparable pair rather than a contradiction. -/
def Incomparable (a b : Carbocation) : Prop :=
  ¬ a.le b ∧ ¬ b.le a

instance instDecidableIncomparable (a b : Carbocation) : Decidable (Incomparable a b) := by
  unfold Incomparable
  infer_instance

theorem le_refl (a : Carbocation) : a.le a :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {a b c : Carbocation} (hab : a.le b) (hbc : b.le c) : a.le c :=
  ⟨Nat.le_trans hab.1 hbc.1, Nat.le_trans hab.2 hbc.2⟩

theorem le_antisymm_features {a b : Carbocation} (hab : a.le b) (hba : b.le a) :
    a.degree = b.degree ∧ a.resonanceCount = b.resonanceCount :=
  ⟨Nat.le_antisymm hab.1 hba.1, Nat.le_antisymm hab.2 hba.2⟩

/-- Outcome of comparing two carbocations in the qualitative poset. -/
inductive QualitativeCmp where
  | less
  | equal
  | greater
  | incomparable
  deriving DecidableEq, Repr

/-- Decidable classifier returning `less`, `equal`, `greater`, or `incomparable`. -/
def compareCarbocations (a b : Carbocation) : QualitativeCmp :=
  if a.le b then
    if b.le a then .equal else .less
  else
    if b.le a then .greater else .incomparable

theorem compareCarbocations_eq_less {a b : Carbocation}
    (h : compareCarbocations a b = .less) : a.lt b := by
  unfold compareCarbocations at h
  by_cases hab : a.le b <;> by_cases hba : b.le a <;> simp [hab, hba] at h
  exact ⟨hab, hba⟩

theorem compareCarbocations_eq_equal {a b : Carbocation}
    (h : compareCarbocations a b = .equal) : a.le b ∧ b.le a := by
  unfold compareCarbocations at h
  by_cases hab : a.le b <;> by_cases hba : b.le a <;> simp [hab, hba] at h
  exact ⟨hab, hba⟩

theorem compareCarbocations_eq_greater {a b : Carbocation}
    (h : compareCarbocations a b = .greater) : b.lt a := by
  unfold compareCarbocations at h
  by_cases hab : a.le b <;> by_cases hba : b.le a <;> simp [hab, hba] at h
  exact ⟨hba, hab⟩

theorem compareCarbocations_eq_incomparable {a b : Carbocation}
    (h : compareCarbocations a b = .incomparable) : Incomparable a b := by
  unfold compareCarbocations at h
  by_cases hab : a.le b <;> by_cases hba : b.le a <;> simp [hab, hba] at h
  exact ⟨hab, hba⟩

/-- Monotonicity predicate for an arbitrary carbocation energy landscape `E : Carbocation → Int`:
higher qualitative stability order implies lower or equal energy. -/
def IsMonotoneEnergy (E : Carbocation → Int) : Prop :=
  ∀ x y, x.le y → E y ≤ E x

/-- Down-set indicator energy anchored at `a`: assigns `0` to cations at least as stable as `a`,
and `1` otherwise. -/
def indicatorEnergy (a x : Carbocation) : Int :=
  if a.le x then 0 else 1

theorem indicatorEnergy_monotone (a : Carbocation) : IsMonotoneEnergy (indicatorEnergy a) := by
  intro x y hxy
  unfold indicatorEnergy
  by_cases hax : a.le x
  · have hay : a.le y := le_trans hax hxy
    simp [hax, hay]
  · simp only [hax, ↓reduceIte]
    by_cases hay : a.le y <;> simp [hay]

/-- **Order-Theoretic Soundness & Completeness Characterization**:
`a.le b` holds in the qualitative poset if and only if `E b ≤ E a` holds across EVERY
monotone energy landscape `E : Carbocation → Int`. The reverse direction constructs an
explicit separating indicator energy when `¬ a.le b`. -/
theorem le_iff_forall_monotone_energy {a b : Carbocation} :
    a.le b ↔ ∀ E : Carbocation → Int, IsMonotoneEnergy E → E b ≤ E a := by
  constructor
  · intro hab E hMono
    exact hMono a b hab
  · intro hAll
    have hInd := hAll (indicatorEnergy a) (indicatorEnergy_monotone a)
    unfold indicatorEnergy at hInd
    have haa : a.le a := le_refl a
    simp only [haa, ↓reduceIte] at hInd
    by_cases hab : a.le b
    · exact hab
    · simp only [hab, ↓reduceIte] at hInd
      omega

/-- **Incomparability Witness Reversal Theorem**:
Whenever two carbocations are qualitatively `Incomparable`, there exist two monotone energy
landscapes `E₁` and `E₂` that strictly disagree on their stability ordering (`E₁ b < E₁ a` vs.
`E₂ a < E₂ b`). Thus refusing to decide an incomparable pair is provably non-conservative. -/
theorem incomparable_witness_reversal {a b : Carbocation} (h : Incomparable a b) :
    ∃ E₁ E₂ : Carbocation → Int,
      IsMonotoneEnergy E₁ ∧ IsMonotoneEnergy E₂ ∧ E₁ b < E₁ a ∧ E₂ a < E₂ b := by
  refine ⟨indicatorEnergy b, indicatorEnergy a,
    indicatorEnergy_monotone b, indicatorEnergy_monotone a, ?_, ?_⟩
  · unfold indicatorEnergy
    have hbb : b.le b := le_refl b
    have hba : ¬ b.le a := h.2
    simp [hbb, hba]
  · unfold indicatorEnergy
    have haa : a.le a := le_refl a
    have hab : ¬ a.le b := h.1
    simp [haa, hab]

/-! ### Standard Benchmark Carbocations -/

def methylCation           : Carbocation := { name := "methyl (CH3+)", degree := 0, resonanceCount := 0 }
def primaryCation          : Carbocation := { name := "primary (RCH2+)", degree := 1, resonanceCount := 0 }
def secondaryCation        : Carbocation := { name := "secondary (R2CH+)", degree := 2, resonanceCount := 0 }
def tertiaryCation         : Carbocation := { name := "tertiary (R3C+)", degree := 3, resonanceCount := 0 }
def primaryAllylicCation   : Carbocation := { name := "primary allylic (CH2=CH-CH2+)", degree := 1, resonanceCount := 1 }
def secondaryAllylicCation : Carbocation := { name := "secondary allylic (CH2=CH-CH+R)", degree := 2, resonanceCount := 1 }

/-- Markovnikov stability trend: `primary < tertiary` holds unconditionally. -/
theorem primary_lt_tertiary : primaryCation.lt tertiaryCation := by decide

/-- Resonance stabilization: `secondary < secondary allylic` holds unconditionally. -/
theorem secondary_lt_secondaryAllylic : secondaryCation.lt secondaryAllylicCation := by decide

/-- Competing effects (`3° saturated` vs. `1° allylic`):
neither dominates in both hyperconjugation and resonance, so the poset honestly flags `Incomparable`. -/
theorem tertiary_incomparable_primaryAllylic :
    Incomparable tertiaryCation primaryAllylicCation := by decide

end Carbocation
end QualitativeOrder
end Orgchem
