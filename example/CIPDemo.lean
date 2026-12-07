import Orgchem

namespace CIPDemo

open Orgchem
open Orgchem.Molecule
open Orgchem.CIP

-- 1. Bromochlorofluoromethane: `C(Br)(Cl)F` (C=0, Br=1, Cl=2, F=3, H=4)
def chbrclf : Molecule := mol!"C(Br)(Cl)F"

theorem chbrclf_chiral_center : findChiralCenters chbrclf = [0] := by decide
theorem chbrclf_br_gt_cl : cipCompare chbrclf 0 1 2 = .gt := by decide
theorem chbrclf_cl_gt_f  : cipCompare chbrclf 0 2 3 = .gt := by decide
theorem chbrclf_f_gt_h   : cipCompare chbrclf 0 3 4 = .gt := by decide

-- 2. Glyceraldehyde: `O=CC(O)CO` (O=0, C1=1, C2=2, O3=3, C4=4, O5=5)
-- C2 (`2`) is chiral, and `-CHO` (`1`) outranks `-CH2OH` (`4`) via the CIP double-bond rule!
def glyceraldehyde : Molecule := mol!"O=CC(O)CO"

theorem glyceraldehyde_chiral_center : findChiralCenters glyceraldehyde = [2] := by decide
theorem glyceraldehyde_cho_gt_ch2oh : cipCompare glyceraldehyde 2 1 4 = .gt := by decide
theorem glyceraldehyde_oh_gt_cho    : cipCompare glyceraldehyde 2 3 1 = .gt := by decide

-- 3. 2-butanol (`CCC(O)C`, chiral at C2) vs 2-propanol (`CC(O)C`, achiral)
def butanol2  : Molecule := mol!"CCC(O)C"
def propanol2 : Molecule := mol!"CC(O)C"

theorem butanol2_chiral   : findChiralCenters butanol2 = [2] := by decide
theorem propanol2_achiral : findChiralCenters propanol2 = [] := by decide

end CIPDemo
