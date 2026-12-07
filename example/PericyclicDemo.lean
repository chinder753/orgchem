import Orgchem

namespace PericyclicDemo

open Orgchem.Pericyclic

/-- Equivalence theorem instantiated for electrocyclic reactions of any π-system size. -/
theorem demo_equivalence (n : Nat) (act : Activation) (rot : Rotation) :
    woodwardHoffmannAllowed n act rot ↔ dewarZimmermanAllowed n act rot :=
  woodwardHoffmann_iff_dewarZimmerman n act rot

/-- Thermal vs. photochemical stereochemical reversal. -/
theorem demo_reversal (n : Nat) (rot : Rotation) :
    woodwardHoffmannAllowed n .thermal rot ↔ ¬ woodwardHoffmannAllowed n .photochemical rot :=
  thermal_photochemical_opposite n rot

-- Concrete 4π / 6π / 8π electrocyclizations
example : woodwardHoffmannAllowed 2 .thermal .conrotatory := by decide
example : woodwardHoffmannAllowed 2 .photochemical .disrotatory := by decide
example : woodwardHoffmannAllowed 3 .thermal .disrotatory := by decide
example : woodwardHoffmannAllowed 3 .photochemical .conrotatory := by decide
example : woodwardHoffmannAllowed 4 .thermal .conrotatory := by decide
example : woodwardHoffmannAllowed 4 .photochemical .disrotatory := by decide

-- Suprafacial cycloadditions
example : cycloadditionAllowed 4 2 .thermal := by decide
example : ¬ cycloadditionAllowed 2 2 .thermal := by decide
example : cycloadditionAllowed 2 2 .photochemical := by decide

end PericyclicDemo
