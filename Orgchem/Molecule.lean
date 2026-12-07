namespace Orgchem

/-- Core organic elements plus Si (silyl protecting groups) and Mg (Grignard). -/
inductive Element where
  | H | C | N | O | F | Cl | Br | I | P | S | Si | Mg
  deriving DecidableEq, Repr, BEq, Inhabited

namespace Element

/-- Neutral ground-state valence electrons. -/
def valenceElectrons : Element → Nat
  | .H  => 1
  | .C  => 4
  | .N  => 5
  | .O  => 6
  | .F  => 7
  | .Cl => 7
  | .Br => 7
  | .I  => 7
  | .P  => 5
  | .S  => 6
  | .Si => 4
  | .Mg => 2

/-- Maximum electrons allowed in the valence shell (duet/octet/expanded octet). -/
def maxValenceShell : Element → Nat
  | .H  => 2
  | .C  => 8
  | .N  => 8
  | .O  => 8
  | .F  => 8
  | .Cl => 8
  | .Br => 8
  | .I  => 8
  | .P  => 10
  | .S  => 12
  | .Si => 8
  | .Mg => 8

def symbol : Element → String
  | .H  => "H"
  | .C  => "C"
  | .N  => "N"
  | .O  => "O"
  | .F  => "F"
  | .Cl => "Cl"
  | .Br => "Br"
  | .I  => "I"
  | .P  => "P"
  | .S  => "S"
  | .Si => "Si"
  | .Mg => "Mg"

end Element

/-- An atom vertex carrying its element, lone pair count, and formal charge. -/
structure Atom where
  elem : Element
  lonePairs : Nat := 0
  formalCharge : Int := 0
  deriving DecidableEq, Repr, BEq

/-- Covalent bond multiplicity (1, 2, or 3). -/
inductive BondOrder where
  | single
  | double
  | triple
  deriving DecidableEq, Repr, BEq

namespace BondOrder

def toNat : BondOrder → Nat
  | .single => 1
  | .double => 2
  | .triple => 3

def inc : BondOrder → Option BondOrder
  | .single => some .double
  | .double => some .triple
  | .triple => none

def dec : BondOrder → Option BondOrder
  | .single => none
  | .double => some .single
  | .triple => some .double

end BondOrder

/-- An undirected covalent bond between atom indices `u` and `v`. -/
structure Bond where
  u : Nat
  v : Nat
  order : BondOrder
  deriving DecidableEq, Repr, BEq

namespace Bond

/-- Check whether `b` connects the unordered pair `{a, c}`. -/
def connects (b : Bond) (a c : Nat) : Bool :=
  (b.u == a && b.v == c) || (b.u == c && b.v == a)

/-- Contribution of bond `b` to the bond-order sum of atom `i`. -/
def incidentOrder (b : Bond) (i : Nat) : Nat :=
  (if b.u == i then b.order.toNat else 0) + (if b.v == i then b.order.toNat else 0)

end Bond

/-- A discrete molecular graph represented by an indexed list of atoms and bonds. -/
structure Molecule where
  atoms : List Atom
  bonds : List Bond
  deriving DecidableEq, Repr, BEq

namespace Molecule

/-- Sum of bond orders incident to atom index `i`. -/
def bondOrderSum (m : Molecule) (i : Nat) : Nat :=
  (m.bonds.map (fun b => b.incidentOrder i)).sum

/-- Total bond order across all bonds in the molecule. -/
def totalBondOrder (m : Molecule) : Nat :=
  (m.bonds.map (fun b => b.order.toNat)).sum

/-- Total number of lone pairs across all atoms. -/
def totalLonePairs (m : Molecule) : Nat :=
  (m.atoms.map (fun a => a.lonePairs)).sum

/-- Total number of valence electrons (2 per lone pair + 2 per bond order). -/
def totalElectrons (m : Molecule) : Nat :=
  2 * m.totalLonePairs + 2 * m.totalBondOrder

/-- Sum of neutral valence electrons of all atoms in the molecule. -/
def totalNeutralValence (m : Molecule) : Nat :=
  (m.atoms.map (fun a => a.elem.valenceElectrons)).sum

/-- Net formal charge of the molecule. -/
def netCharge (m : Molecule) : Int :=
  (m.atoms.map (fun a => a.formalCharge)).sum

/-- Number of atoms of a specific element. -/
def countElement (m : Molecule) (e : Element) : Nat :=
  (m.atoms.filter (fun a => a.elem == e)).length

/-- Simple molecular formula string (Hill-like ordering for common elements). -/
def formula (m : Molecule) : String :=
  let elems : List Element := [.C, .H, .Br, .Cl, .F, .I, .Mg, .N, .O, .P, .S, .Si]
  let parts := elems.filterMap fun e =>
    let n := m.countElement e
    if n == 0 then none
    else if n == 1 then some e.symbol
    else some s!"{e.symbol}{n}"
  String.join parts

/-- Every bond references two distinct, in-bounds atom indices. -/
def ValidBondEndpoints (m : Molecule) : Prop :=
  ∀ b ∈ m.bonds, b.u < m.atoms.length ∧ b.v < m.atoms.length ∧ b.u ≠ b.v

/-- No two distinct bond entries connect the same unordered pair of atoms. -/
def NoDuplicateBonds (m : Molecule) : Prop :=
  ∀ i (hi : i < m.bonds.length) j (hj : j < m.bonds.length),
    i < j → (m.bonds[i]'hi).connects (m.bonds[j]'hj).u (m.bonds[j]'hj).v = false

/-- Every atom's formal charge obeys `FC = V - (2 * LP + B)`. -/
def FormalChargeConsistent (m : Molecule) : Prop :=
  ∀ i (hi : i < m.atoms.length),
    let a := m.atoms[i]'hi
    a.formalCharge = (a.elem.valenceElectrons : Int) - (2 * a.lonePairs + m.bondOrderSum i : Int)

/-- Every atom obeys its valence shell electron limit (duet/octet/expanded octet). -/
def ValenceShellValid (m : Molecule) : Prop :=
  ∀ i (hi : i < m.atoms.length),
    let a := m.atoms[i]'hi
    2 * (a.lonePairs + m.bondOrderSum i) ≤ a.elem.maxValenceShell

/-- Complete structural and electronic validity predicate for a molecule. -/
structure ValidMolecule (m : Molecule) : Prop where
  validEndpoints : m.ValidBondEndpoints
  noDuplicates : m.NoDuplicateBonds
  formalChargeOk : m.FormalChargeConsistent
  valenceShellOk : m.ValenceShellValid

-- Decidable instances for automatic checking via `decide`

instance instDecidableValidBondEndpoints (m : Molecule) : Decidable m.ValidBondEndpoints := by
  unfold ValidBondEndpoints
  infer_instance

def checkNoDuplicateBonds (bonds : List Bond) : Bool :=
  (List.range bonds.length).all fun i =>
    (List.range bonds.length).all fun j =>
      if i < j then
        if hi : i < bonds.length then
          if hj : j < bonds.length then
            !(bonds[i]'hi).connects (bonds[j]'hj).u (bonds[j]'hj).v
          else true
        else true
      else true

theorem checkNoDuplicateBonds_eq_true_iff (m : Molecule) :
    checkNoDuplicateBonds m.bonds = true ↔ m.NoDuplicateBonds := by
  unfold checkNoDuplicateBonds NoDuplicateBonds
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi j hj hij
    have := h i hi j hj
    simp [hij, hi, hj] at this
    exact this
  · intro h i hi j hj
    by_cases hij : i < j
    · simp [hij, hi, hj]
      exact h i hi j hj hij
    · simp [hij]

instance instDecidableNoDuplicateBonds (m : Molecule) : Decidable m.NoDuplicateBonds :=
  decidable_of_iff (checkNoDuplicateBonds m.bonds = true) (checkNoDuplicateBonds_eq_true_iff m)

def checkFormalChargeConsistent (m : Molecule) : Bool :=
  (List.range m.atoms.length).all fun i =>
    if hi : i < m.atoms.length then
      let a := m.atoms[i]'hi
      a.formalCharge == (a.elem.valenceElectrons : Int) - (2 * a.lonePairs + m.bondOrderSum i : Int)
    else true

theorem checkFormalChargeConsistent_eq_true_iff (m : Molecule) :
    checkFormalChargeConsistent m = true ↔ m.FormalChargeConsistent := by
  unfold checkFormalChargeConsistent FormalChargeConsistent
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have := h i hi
    simp [hi] at this
    exact this
  · intro h i hi
    simp [hi]
    exact h i hi

instance instDecidableFormalChargeConsistent (m : Molecule) : Decidable m.FormalChargeConsistent :=
  decidable_of_iff (checkFormalChargeConsistent m = true) (checkFormalChargeConsistent_eq_true_iff m)

def checkValenceShellValid (m : Molecule) : Bool :=
  (List.range m.atoms.length).all fun i =>
    if hi : i < m.atoms.length then
      let a := m.atoms[i]'hi
      decide (2 * (a.lonePairs + m.bondOrderSum i) ≤ a.elem.maxValenceShell)
    else true

theorem checkValenceShellValid_eq_true_iff (m : Molecule) :
    checkValenceShellValid m = true ↔ m.ValenceShellValid := by
  unfold checkValenceShellValid ValenceShellValid
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have := h i hi
    simp [hi] at this
    exact this
  · intro h i hi
    simp [hi]
    exact h i hi

instance instDecidableValenceShellValid (m : Molecule) : Decidable m.ValenceShellValid :=
  decidable_of_iff (checkValenceShellValid m = true) (checkValenceShellValid_eq_true_iff m)

instance instDecidableValidMolecule (m : Molecule) : Decidable m.ValidMolecule :=
  if h1 : m.ValidBondEndpoints then
    if h2 : m.NoDuplicateBonds then
      if h3 : m.FormalChargeConsistent then
        if h4 : m.ValenceShellValid then
          isTrue ⟨h1, h2, h3, h4⟩
        else isFalse fun h => h4 h.valenceShellOk
      else isFalse fun h => h3 h.formalChargeOk
    else isFalse fun h => h2 h.noDuplicates
  else isFalse fun h => h1 h.validEndpoints

/-! ### Fundamental Conservation & Graph Theorems -/

private theorem list_sum_eq_zero_of_forall (l : List Nat) (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.sum_cons, h a (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem sum_range_ite_eq (n k val : Nat) (hk : k < n) :
    ((List.range n).map (fun i => if k == i then val else 0)).sum = val := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hkn : k = n
    · subst hkn
      have hzero : ((List.range k).map (fun i => if k == i then val else 0)).sum = 0 := by
        apply list_sum_eq_zero_of_forall
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        have hne : (k == i) = false := beq_false_of_ne (by omega)
        simp [hne]
      rw [hzero]
      simp
    · have hk' : k < n := by omega
      have hne : (k == n) = false := beq_false_of_ne hkn
      rw [ih hk', hne]
      simp

private theorem sum_map_add_nat {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_map_incidentOrder_single (n : Nat) (b : Bond) (hu : b.u < n) (hv : b.v < n) :
    ((List.range n).map (fun i => b.incidentOrder i)).sum = 2 * b.order.toNat := by
  unfold Bond.incidentOrder
  rw [sum_map_add_nat]
  rw [sum_range_ite_eq n b.u b.order.toNat hu]
  rw [sum_range_ite_eq n b.v b.order.toNat hv]
  omega

private theorem sum_range_bonds_sum (n : Nat) (bs : List Bond)
    (hvalid : ∀ b ∈ bs, b.u < n ∧ b.v < n) :
    ((List.range n).map (fun i => (bs.map (fun b => b.incidentOrder i)).sum)).sum =
      2 * (bs.map (fun b => b.order.toNat)).sum := by
  induction bs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.mul_zero]
    apply list_sum_eq_zero_of_forall
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩
    rfl
  | cons b bs ih =>
    have hb : b.u < n ∧ b.v < n := hvalid b (List.mem_cons_self ..)
    have hbs : ∀ b' ∈ bs, b'.u < n ∧ b'.v < n := fun b' hb' =>
      hvalid b' (List.mem_cons_of_mem _ hb')
    have hsplit :
        ((List.range n).map (fun i => ((b :: bs).map (fun b' => b'.incidentOrder i)).sum)).sum =
        ((List.range n).map (fun i => b.incidentOrder i)).sum +
        ((List.range n).map (fun i => (bs.map (fun b' => b'.incidentOrder i)).sum)).sum := by
      simp only [List.map_cons, List.sum_cons]
      exact sum_map_add_nat (List.range n) (fun i => b.incidentOrder i)
        (fun i => (bs.map (fun b' => b'.incidentOrder i)).sum)
    rw [hsplit, sum_map_incidentOrder_single n b hb.1 hb.2, ih hbs]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Handshaking Lemma for Molecular Graphs**:
The sum of bond orders over all atoms equals twice the total bond order of the molecule. -/
theorem handshaking_lemma (m : Molecule) (h : m.ValidBondEndpoints) :
    ((List.range m.atoms.length).map (fun i => m.bondOrderSum i)).sum = 2 * m.totalBondOrder := by
  unfold bondOrderSum totalBondOrder
  exact sum_range_bonds_sum m.atoms.length m.bonds (fun b hb => ⟨(h b hb).1, (h b hb).2.1⟩)

private theorem sum_int_map_sub {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_int_map_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_nat_cast_int {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun x => (f x : Int))).sum = ((l.map f).sum : Int) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem map_list_eq_map_range {α β : Type} (d : β) (l : List α) (f : α → β) :
    l.map f = (List.range l.length).map (fun i =>
      if hi : i < l.length then f (l[i]'hi) else d) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < l.length := by simpa using h1
    simp [hi]

/-- **Total Valence Electron Conservation Theorem**:
In any valid molecule, the total number of valence electrons (`2 * lonePairs + 2 * totalBondOrder`)
equals the sum of neutral valence electrons minus the net formal charge. -/
theorem totalElectrons_eq_valence_minus_charge (m : Molecule) (h : m.ValidMolecule) :
    (m.totalElectrons : Int) = (m.totalNeutralValence : Int) - m.netCharge := by
  have hfc := h.formalChargeOk
  have hnet : m.netCharge =
      ((List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then
          ((m.atoms[i]'hi).elem.valenceElectrons : Int) -
          (2 * (m.atoms[i]'hi).lonePairs + m.bondOrderSum i : Int)
        else 0)).sum := by
    unfold netCharge
    rw [map_list_eq_map_range (0 : Int) m.atoms (fun a => a.formalCharge)]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [hi, dite_true]
    exact hfc i hi
  have hval : (m.totalNeutralValence : Int) =
      ((List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then ((m.atoms[i]'hi).elem.valenceElectrons : Int) else 0)).sum := by
    unfold totalNeutralValence
    rw [← sum_nat_cast_int]
    rw [map_list_eq_map_range (0 : Int) m.atoms (fun a => (a.elem.valenceElectrons : Int))]
  have hlp : (2 * m.totalLonePairs : Int) =
      ((List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then (2 * (m.atoms[i]'hi).lonePairs : Int) else 0)).sum := by
    unfold totalLonePairs
    have h2 : (2 * (m.atoms.map (fun a => a.lonePairs)).sum : Int) =
        ((m.atoms.map (fun a => (2 * a.lonePairs : Int))).sum) := by
      have : ∀ l : List Atom, (2 * (l.map (fun a => a.lonePairs)).sum : Int) =
          (l.map (fun a => (2 * a.lonePairs : Int))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          omega
      exact this m.atoms
    rw [h2, map_list_eq_map_range (0 : Int) m.atoms (fun a => (2 * a.lonePairs : Int))]
  have hbo : (2 * m.totalBondOrder : Int) =
      ((List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then (m.bondOrderSum i : Int) else 0)).sum := by
    have hhs := handshaking_lemma m h.validEndpoints
    have hhsInt : (2 * m.totalBondOrder : Int) =
        (((List.range m.atoms.length).map (fun i => m.bondOrderSum i)).sum : Int) := by
      omega
    rw [hhsInt, ← sum_nat_cast_int]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp [hi]
  have hsplit :
      ((List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then
          ((m.atoms[i]'hi).elem.valenceElectrons : Int) -
          (2 * (m.atoms[i]'hi).lonePairs + m.bondOrderSum i : Int)
        else 0)).sum =
      ((List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then ((m.atoms[i]'hi).elem.valenceElectrons : Int) else 0)).sum -
      (((List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then (2 * (m.atoms[i]'hi).lonePairs : Int) else 0)).sum +
       ((List.range m.atoms.length).map (fun i =>
        if hi : i < m.atoms.length then (m.bondOrderSum i : Int) else 0)).sum) := by
    rw [← sum_int_map_add, ← sum_int_map_sub]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [hi, dite_true]
  unfold totalElectrons
  omega

/-- **Closed-Shell Parity Corollary**:
For any valid molecule, `totalNeutralValence - netCharge` is always even. -/
theorem even_valence_minus_charge (m : Molecule) (h : m.ValidMolecule) :
    ((m.totalNeutralValence : Int) - m.netCharge) % 2 = 0 := by
  have hcons := totalElectrons_eq_valence_minus_charge m h
  unfold totalElectrons at hcons
  omega

end Molecule
end Orgchem
