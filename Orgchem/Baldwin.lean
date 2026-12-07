namespace Orgchem
namespace Baldwin

/-- Ring-closure bond cleavage / cyclization topology (`exo` vs `endo`). -/
inductive ExoEndo where
  | exo
  | endo
  deriving DecidableEq, Repr

/-- Hybridization of the electrophilic atom being attacked (`tet`=sp³, `trig`=sp², `dig`=sp). -/
inductive Hybridization where
  | tet
  | trig
  | dig
  deriving DecidableEq, Repr

/-- Baldwin's ring-closure rules for 3- to 7-membered rings. -/
def baldwinFavored (ringSize : Nat) (mode : ExoEndo) (hyb : Hybridization) : Bool :=
  match mode, hyb with
  | .exo, .tet   => 3 ≤ ringSize && ringSize ≤ 7
  | .endo, .tet  => false
  | .exo, .trig  => 3 ≤ ringSize && ringSize ≤ 7
  | .endo, .trig => 6 ≤ ringSize && ringSize ≤ 7
  | .exo, .dig   => 5 ≤ ringSize && ringSize ≤ 7
  | .endo, .dig  => 3 ≤ ringSize && ringSize ≤ 7

def BaldwinFavored (ringSize : Nat) (mode : ExoEndo) (hyb : Hybridization) : Prop :=
  baldwinFavored ringSize mode hyb = true

instance instDecidableBaldwinFavored (ringSize : Nat) (mode : ExoEndo) (hyb : Hybridization) :
    Decidable (BaldwinFavored ringSize mode hyb) := by
  unfold BaldwinFavored
  infer_instance

/-! ### Classical Textbook Cyclization Theorems -/

theorem five_exo_trig_favored : BaldwinFavored 5 .exo .trig := by decide
theorem five_endo_trig_disfavored : ¬ BaldwinFavored 5 .endo .trig := by decide
theorem six_endo_trig_favored : BaldwinFavored 6 .endo .trig := by decide

theorem five_exo_dig_favored : BaldwinFavored 5 .exo .dig := by decide
theorem four_exo_dig_disfavored : ¬ BaldwinFavored 4 .exo .dig := by decide

theorem six_endo_tet_disfavored : ¬ BaldwinFavored 6 .endo .tet := by decide
theorem six_exo_tet_favored : BaldwinFavored 6 .exo .tet := by decide

end Baldwin
end Orgchem
