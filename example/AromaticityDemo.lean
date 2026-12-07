import Orgchem

namespace AromaticityDemo

open Orgchem
open Orgchem.Aromaticity

-- 1. 6π Hückel aromatic systems
theorem benzene_aromatic :
    classifyAromaticity (mol!"c1ccccc1") = .aromatic := by decide

theorem pyridine_aromatic :
    classifyAromaticity (mol!"c1ccncc1") = .aromatic := by decide

theorem pyrrole_aromatic :
    classifyAromaticity (mol!"[nH]1cccc1") = .aromatic := by decide

theorem cyclopentadienyl_anion_aromatic :
    classifyAromaticity (mol!"C1=C[CH-]C=C1") = .aromatic := by decide

theorem tropylium_cation_aromatic :
    classifyAromaticity (mol!"C1=CC=C[CH+]C=C1") = .aromatic := by decide

theorem naphthalene_10pi_aromatic :
    classifyAromaticity (mol!"c1ccc2ccccc2c1") = .aromatic ∧
    Symmetry.delocalizedCarbon13NMRSignals (mol!"c1ccc2ccccc2c1") = 3 := by decide

theorem indole_10pi_aromatic :
    classifyAromaticity (mol!"c1ccc2[nH]ccc2c1") = .aromatic := by decide

-- 2. 4π antiaromatic (Hückel) vs aromatic (Baird excited state)
theorem cyclobutadiene_antiaromatic :
    classifyAromaticity (mol!"C1=CC=C1") = .antiaromatic := by decide

theorem cyclobutadiene_baird_aromatic :
    classifyBairdAromaticity (mol!"C1=CC=C1") = .aromatic := by decide

-- 3. Non-aromatic saturated-carbon ring (cyclopentadiene)
theorem cyclopentadiene_nonAromatic :
    classifyAromaticity (mol!"C1=CCC=C1") = .nonAromatic := by decide

-- 4. Formal Hückel-Baird duality theorem
example : huckelClass 6 = .aromatic ↔ bairdClass 6 = .antiaromatic :=
  (huckel_baird_duality 6 (by decide)).1

end AromaticityDemo
