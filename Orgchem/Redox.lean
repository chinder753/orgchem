import Orgchem.Molecule

namespace Orgchem

/-- Scaled Pauling electronegativity (x100) for integer comparison without floats. -/
def Element.electronegativity : Element → Nat
  | .H  => 220
  | .C  => 255
  | .N  => 304
  | .O  => 344
  | .F  => 398
  | .Cl => 316
  | .Br => 296
  | .I  => 266
  | .P  => 219
  | .S  => 258
  | .Si => 190
  | .Mg => 131

namespace Redox

open Molecule

/-- Oxidation state contribution to an atom of `eSelf` from a bond of order `ord`
to an atom of `eOther` (ionic approximation: electrons go to the more electronegative atom). -/
def bondOxContrib (eSelf eOther : Element) (ord : BondOrder) : Int :=
  if eOther.electronegativity > eSelf.electronegativity then
    (ord.toNat : Int)
  else if eOther.electronegativity < eSelf.electronegativity then
    -(ord.toNat : Int)
  else
    0

/-- Antisymmetry of bond oxidation contributions across the two bonded atoms. -/
theorem bondOxContrib_antisymm (e1 e2 : Element) (ord : BondOrder) :
    bondOxContrib e1 e2 ord + bondOxContrib e2 e1 ord = 0 := by
  unfold bondOxContrib
  by_cases h1 : e2.electronegativity > e1.electronegativity
  · have h2 : ¬ (e1.electronegativity > e2.electronegativity) := by omega
    simp [h1, h2]
    omega
  · by_cases h2 : e2.electronegativity < e1.electronegativity
    · simp [h1, h2]
      omega
    · have heq : e1.electronegativity = e2.electronegativity := by omega
      simp [heq]

end Redox

/-- Per-atom oxidation state of atom `i` in molecule `m`:
formal charge plus the sum of electronegativity-allocated bond contributions. -/
def Molecule.oxidationState (m : Molecule) (i : Nat) : Int :=
  match m.atoms[i]? with
  | none => 0
  | some a =>
    let bondSum : Int :=
      (m.bonds.map fun b =>
        if b.u == i then
          match m.atoms[b.v]? with
          | some other => Redox.bondOxContrib a.elem other.elem b.order
          | none => 0
        else if b.v == i then
          match m.atoms[b.u]? with
          | some other => Redox.bondOxContrib a.elem other.elem b.order
          | none => 0
        else 0).sum
    a.formalCharge + bondSum

/-- Sum of oxidation states over all carbon atoms in `m`. -/
def Molecule.carbonOxidationState (m : Molecule) : Int :=
  ((List.range m.atoms.length).map fun i =>
    match m.atoms[i]? with
    | some a => if a.elem == .C then m.oxidationState i else 0
    | none => 0).sum

/-- Sum of oxidation states over all atoms in `m`. -/
def Molecule.totalOxidationState (m : Molecule) : Int :=
  ((List.range m.atoms.length).map fun i => m.oxidationState i).sum

private def bondOxAt (atoms : List Atom) (b : Bond) (i : Nat) : Int :=
  match atoms[i]? with
  | none => 0
  | some a =>
    if b.u == i then
      match atoms[b.v]? with
      | some other => Redox.bondOxContrib a.elem other.elem b.order
      | none => 0
    else if b.v == i then
      match atoms[b.u]? with
      | some other => Redox.bondOxContrib a.elem other.elem b.order
      | none => 0
    else 0

private theorem list_sum_int_eq_zero_of_forall (l : List Int) (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.sum_cons, h a (List.mem_cons_self ..), Int.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem sum_int_map_add' {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_range_ite_int (n k : Nat) (val : Int) (hk : k < n) :
    ((List.range n).map (fun i => if i == k then val else 0)).sum = val := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    by_cases hkn : k = n
    · subst hkn
      have hzero : ((List.range k).map (fun i => if i == k then val else 0)).sum = 0 := by
        apply list_sum_int_eq_zero_of_forall
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        have hne : (i == k) = false := beq_false_of_ne (by omega)
        simp [hne]
      rw [hzero]
      simp
    · have hk' : k < n := by omega
      have hne : (n == k) = false := beq_false_of_ne (Ne.symm hkn)
      rw [ih hk', hne]
      simp

private theorem sum_range_bondOxAt_single (atoms : List Atom) (b : Bond)
    (hu : b.u < atoms.length) (hv : b.v < atoms.length) (hne : b.u ≠ b.v) :
    ((List.range atoms.length).map (fun i => bondOxAt atoms b i)).sum = 0 := by
  let valU : Int := Redox.bondOxContrib (atoms[b.u]'hu).elem (atoms[b.v]'hv).elem b.order
  let valV : Int := Redox.bondOxContrib (atoms[b.v]'hv).elem (atoms[b.u]'hu).elem b.order
  have hpoint : ∀ i ∈ List.range atoms.length,
      bondOxAt atoms b i =
        (if i == b.u then valU else 0) + (if i == b.v then valV else 0) := by
    intro i hi
    rw [List.mem_range] at hi
    unfold bondOxAt
    simp only [List.getElem?_eq_getElem hi]
    by_cases hiu : i = b.u
    · subst hiu
      have huv : (b.u == b.v) = false := beq_false_of_ne hne
      simp [huv, List.getElem?_eq_getElem hv, valU]
    · by_cases hiv : i = b.v
      · subst hiv
        have hvu : (b.u == b.v) = false := beq_false_of_ne hne
        have hvu' : (b.v == b.u) = false := beq_false_of_ne (Ne.symm hne)
        simp [hvu, hvu', List.getElem?_eq_getElem hu, valV]
      · have h1 : (b.u == i) = false := beq_false_of_ne (Ne.symm hiu)
        have h2 : (b.v == i) = false := beq_false_of_ne (Ne.symm hiv)
        have h3 : (i == b.u) = false := beq_false_of_ne hiu
        have h4 : (i == b.v) = false := beq_false_of_ne hiv
        simp [h1, h2, h3, h4]
  have hmap : (List.range atoms.length).map (fun i => bondOxAt atoms b i) =
      (List.range atoms.length).map
        (fun i => (if i == b.u then valU else 0) + (if i == b.v then valV else 0)) :=
    List.map_congr_left hpoint
  rw [hmap, sum_int_map_add']
  rw [sum_range_ite_int atoms.length b.u valU hu]
  rw [sum_range_ite_int atoms.length b.v valV hv]
  exact Redox.bondOxContrib_antisymm (atoms[b.u]'hu).elem (atoms[b.v]'hv).elem b.order

private theorem sum_range_bondOxAt_bonds (atoms : List Atom) (bs : List Bond)
    (hvalid : ∀ b ∈ bs, b.u < atoms.length ∧ b.v < atoms.length ∧ b.u ≠ b.v) :
    ((List.range atoms.length).map (fun i => (bs.map (fun b => bondOxAt atoms b i)).sum)).sum = 0 := by
  induction bs with
  | nil =>
    apply list_sum_int_eq_zero_of_forall
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩
    rfl
  | cons b bs ih =>
    have hb := hvalid b (List.mem_cons_self ..)
    have hbs : ∀ b' ∈ bs, b'.u < atoms.length ∧ b'.v < atoms.length ∧ b'.u ≠ b'.v :=
      fun b' hb' => hvalid b' (List.mem_cons_of_mem _ hb')
    have hsplit :
        ((List.range atoms.length).map (fun i => ((b :: bs).map (fun b' => bondOxAt atoms b' i)).sum)).sum =
        ((List.range atoms.length).map (fun i => bondOxAt atoms b i)).sum +
        ((List.range atoms.length).map (fun i => (bs.map (fun b' => bondOxAt atoms b' i)).sum)).sum := by
      simp only [List.map_cons, List.sum_cons]
      exact sum_int_map_add' (List.range atoms.length) (fun i => bondOxAt atoms b i)
        (fun i => (bs.map (fun b' => bondOxAt atoms b' i)).sum)
    rw [hsplit, sum_range_bondOxAt_single atoms b hb.1 hb.2.1 hb.2.2, ih hbs]
    rfl

private theorem oxidationState_eq_fc_plus_bondOxAt (m : Molecule) (i : Nat) (hi : i < m.atoms.length) :
    m.oxidationState i = (m.atoms[i]'hi).formalCharge + (m.bonds.map (fun b => bondOxAt m.atoms b i)).sum := by
  unfold Molecule.oxidationState
  simp only [List.getElem?_eq_getElem hi]
  congr 1
  congr 1
  apply List.map_congr_left
  intro b _
  unfold bondOxAt
  simp only [List.getElem?_eq_getElem hi]

private theorem map_atoms_fc_eq_range (atoms : List Atom) :
    (atoms.map (fun a => a.formalCharge)).sum =
      ((List.range atoms.length).map (fun i =>
        if hi : i < atoms.length then (atoms[i]'hi).formalCharge else 0)).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < atoms.length := by simpa using h1
    simp [hi]

/-- **Total Oxidation State Conservation Law**:
For any molecule with valid bond endpoints, the sum of all atomic oxidation states
equals the net formal charge of the molecule. -/
theorem totalOxidationState_eq_netCharge (m : Molecule) (h : m.ValidBondEndpoints) :
    m.totalOxidationState = m.netCharge := by
  unfold Molecule.totalOxidationState Molecule.netCharge
  have hpoint : ∀ i ∈ List.range m.atoms.length,
      m.oxidationState i =
        (if hi : i < m.atoms.length then (m.atoms[i]'hi).formalCharge else 0) +
        (m.bonds.map (fun b => bondOxAt m.atoms b i)).sum := by
    intro i hi
    rw [List.mem_range] at hi
    simp only [hi, dite_true]
    exact oxidationState_eq_fc_plus_bondOxAt m i hi
  have hmap : (List.range m.atoms.length).map (fun i => m.oxidationState i) =
      (List.range m.atoms.length).map (fun i =>
        (if hi : i < m.atoms.length then (m.atoms[i]'hi).formalCharge else 0) +
        (m.bonds.map (fun b => bondOxAt m.atoms b i)).sum) :=
    List.map_congr_left hpoint
  rw [hmap, sum_int_map_add', sum_range_bondOxAt_bonds m.atoms m.bonds h, Int.add_zero]
  exact (map_atoms_fc_eq_range m.atoms).symm

namespace Redox

/-! ### Redox-Neutral Libraries and Unreachability Theorems -/

/-- A reaction rule relates reactant and product molecules. -/
abbrev ReactionRule := Molecule → Molecule → Prop

/-- A reaction rule is redox-neutral on carbon if it preserves `carbonOxidationState`. -/
def RedoxNeutral (R : ReactionRule) : Prop :=
  ∀ m m', R m m' → m'.carbonOxidationState = m.carbonOxidationState

/-- Finite multi-step reachability under a library of reaction rules `Lib`. -/
inductive Reachable (Lib : List ReactionRule) : Molecule → Molecule → Prop where
  | refl (m : Molecule) : Reachable Lib m m
  | step {m₁ m₂ m₃ : Molecule} (R : ReactionRule) (hLib : R ∈ Lib)
      (hR : R m₁ m₂) (rest : Reachable Lib m₂ m₃) : Reachable Lib m₁ m₃

/-- **Carbon Oxidation State Invariance**:
Any sequence of reactions drawn from a redox-neutral library preserves `carbonOxidationState`. -/
theorem redoxNeutral_preserves_carbonOxidationState
    (Lib : List ReactionRule)
    (hNeutral : ∀ R ∈ Lib, RedoxNeutral R)
    {m₁ m₂ : Molecule}
    (hReach : Reachable Lib m₁ m₂) :
    m₂.carbonOxidationState = m₁.carbonOxidationState := by
  induction hReach with
  | refl _ => rfl
  | step R hLib hR _ ih =>
    have hStep := (hNeutral R hLib) _ _ hR
    exact ih.trans hStep

/-- **Redox-Neutral Unreachability Theorem**:
If `m₁` and `m₂` differ in `carbonOxidationState`, no finite sequence of redox-neutral
transformations can ever convert `m₁` into `m₂`. -/
theorem redoxNeutral_unreachable
    (Lib : List ReactionRule)
    (hNeutral : ∀ R ∈ Lib, RedoxNeutral R)
    {m₁ m₂ : Molecule}
    (hDiff : m₁.carbonOxidationState ≠ m₂.carbonOxidationState) :
    ¬ Reachable Lib m₁ m₂ := by
  intro hReach
  have hEq := redoxNeutral_preserves_carbonOxidationState Lib hNeutral hReach
  exact hDiff hEq.symm

end Redox
end Orgchem
