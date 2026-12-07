import Orgchem.Molecule
import Orgchem.Substructure
import Orgchem.Symmetry

namespace Orgchem
namespace Aromaticity

open Molecule
open Symmetry

/-- Hückel / Baird π-ring aromaticity classification. -/
inductive AromaticityClass where
  | aromatic
  | antiaromatic
  | nonAromatic
  deriving DecidableEq, Repr

/-- Ground-state Hückel rule for a conjugated monocyclic π-electron count:
- `4k + 2` (`pi % 4 = 2`) → `.aromatic`
- `4k` (`pi > 0` and `pi % 4 = 0`) → `.antiaromatic`
- otherwise → `.nonAromatic`. -/
def huckelClass (piElectrons : Nat) : AromaticityClass :=
  if piElectrons % 4 == 2 then .aromatic
  else if piElectrons > 0 && piElectrons % 4 == 0 then .antiaromatic
  else .nonAromatic

/-- Excited-state Baird rule (reverses Hückel aromaticity vs. antiaromaticity):
- `4k` (`pi > 0` and `pi % 4 = 0`) → `.aromatic`
- `4k + 2` (`pi % 4 = 2`) → `.antiaromatic`
- otherwise → `.nonAromatic`. -/
def bairdClass (piElectrons : Nat) : AromaticityClass :=
  if piElectrons > 0 && piElectrons % 4 == 0 then .aromatic
  else if piElectrons % 4 == 2 then .antiaromatic
  else .nonAromatic

/-- **Hückel-Baird Excited-State Duality Theorem**:
For any positive π-electron count, Hückel aromaticity is logically equivalent
to Baird antiaromaticity, and Hückel antiaromaticity is equivalent to Baird aromaticity. -/
theorem huckel_baird_duality (e : Nat) (hPos : e > 0) :
    (huckelClass e = .aromatic ↔ bairdClass e = .antiaromatic) ∧
    (huckelClass e = .antiaromatic ↔ bairdClass e = .aromatic) := by
  unfold huckelClass bairdClass
  have hlt : e % 4 < 4 := Nat.mod_lt e (by decide)
  cases hmod : e % 4 with
  | zero => simp [hPos]
  | succ k =>
    cases k with
    | zero => simp [hPos]
    | succ k' =>
      cases k' with
      | zero => simp [hPos]
      | succ k'' =>
        have hk : k'' = 0 := by omega
        subst hk
        simp [hPos]

/-! ### Graph-Level Conjugated Ring Detection & π-Electron Counting -/

/-- Enumerate simple cycles of exact length `k` (`k ≥ 3`) in `sk`. -/
abbrev findCyclesOfLength (sk : HeavySkeleton) (k : Nat) : List (List Nat) :=
  sk.findCyclesOfLength k

/-- List `(ringSize, piElectrons)` pairs for all conjugated 4–7 and fused 9–10 membered rings in `m`. -/
def ringPiElectronCounts (m : Molecule) : List (Nat × Nat) :=
  let sk := m.heavySkeleton
  let raw := [4, 5, 6, 7, 9, 10].flatMap fun len =>
    (sk.findCyclesOfLength len).filterMap fun cyc =>
      (sk.cyclePiCount cyc).map fun pi => (len, pi)
  raw.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Classify ground-state Hückel aromaticity of a molecule from its conjugated rings. -/
def classifyAromaticity (m : Molecule) : AromaticityClass :=
  let classes := (ringPiElectronCounts m).map fun (_, pi) => huckelClass pi
  if classes.contains .aromatic then .aromatic
  else if classes.contains .antiaromatic then .antiaromatic
  else .nonAromatic

/-- Classify excited-state Baird aromaticity of a molecule from its conjugated rings. -/
def classifyBairdAromaticity (m : Molecule) : AromaticityClass :=
  let classes := (ringPiElectronCounts m).map fun (_, pi) => bairdClass pi
  if classes.contains .aromatic then .aromatic
  else if classes.contains .antiaromatic then .antiaromatic
  else .nonAromatic

end Aromaticity
end Orgchem
