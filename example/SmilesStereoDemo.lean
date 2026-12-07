import Orgchem

namespace SmilesStereoDemo

open Orgchem
open Orgchem.Smiles
open Orgchem.Stereochem

-- 1. Tetrahedral `@` / `@@` markers and CIP-derived (R)/(S) configurations
example : ((parseSmilesStereo "[C@H](Br)(Cl)F").map (·.chiralTags)) = .ok [(0, .ccw)] := by decide
example : ((parseSmilesStereo "[C@@H](Br)(Cl)F").map (·.chiralTags)) = .ok [(0, .cw)] := by decide

-- Equivalent Daylight SMILES for (R)-CHBrClF and (S)-CHBrClF, plus L-alanine (S):
example : ((parseSmilesStereo "[C@H](Br)(Cl)F").map inferRSConfigs) = .ok [(0, .R)] := by decide
example : ((parseSmilesStereo "Br[C@@H](Cl)F").map inferRSConfigs) = .ok [(1, .R)] := by decide
example : ((parseSmilesStereo "[C@@H](Br)(Cl)F").map inferRSConfigs) = .ok [(0, .S)] := by decide
example : ((parseSmilesStereo "Br[C@H](Cl)F").map inferRSConfigs) = .ok [(1, .S)] := by decide
example : ((parseSmilesStereo "N[C@@H](C)C(=O)O").map inferRSConfigs) = .ok [(1, .S)] := by decide

-- 2. Disubstituted alkene E/Z
example : ((parseSmilesStereo "F/C=C/F").map (·.ezBonds)) = .ok [(1, 2, .E)] := by decide
example : ((parseSmilesStereo "F/C=C\\F").map (·.ezBonds)) = .ok [(1, 2, .Z)] := by decide

-- 3. Trisubstituted CIP-driven E/Z:
-- On C1 of `Cl/C(F)=C/Br`, Cl (Z=17) outranks F (Z=9), so `Cl/` (down) vs `/Br` (up) gives `E`.
example : ((parseSmilesStereo "Cl/C(F)=C/Br").map (·.ezBonds)) = .ok [(1, 3, .E)] := by decide

-- On C1 of `F/C(Cl)=C/Br`, `F/` puts F down, hence higher-priority Cl is inferred UP,
-- on the same side as `/Br` (up) -> `Z`!
example : ((parseSmilesStereo "F/C(Cl)=C/Br").map (·.ezBonds)) = .ok [(1, 3, .Z)] := by decide

end SmilesStereoDemo
