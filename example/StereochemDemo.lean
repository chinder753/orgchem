import Orgchem

namespace StereochemDemo

open Orgchem.Stereochem

-- 1. Initial chiral center (R)-CHBrClF derived from S_4 inversion parity & CIP priority
example : cipConfig ligandPriority chiralCHBrClF = .R := chiralCHBrClF_is_R

-- 2. Priority-preserving backside SN2 with I- derives Walden inversion (R -> S)
example : cipConfig ligandPriority (backsideAttack chiralCHBrClF "I" 0) = .S :=
  single_sn2_iodide_inverts_to_S

-- 3. Famous CIP subtlety: physical umbrella inversion with SH- flips spectator slots,
--    yet SH(16) < Cl(17) shifts CIP priority so the formal label remains (R)!
example : cipConfig ligandPriority (backsideAttack chiralCHBrClF "SH" 0) = .R :=
  single_sn2_thiolate_retains_R_label

-- 4. Physical double-inversion geometry (NGP): two consecutive backside attacks restore spectator positions
example {α : Type} (ligands : Fin 4 → α) (nu₁ nu₂ : α) (pos : Fin 4) :
    backsideAttack (backsideAttack ligands nu₁ pos) nu₂ pos =
      (fun i => if i == pos then nu₂ else ligands i) :=
  double_backsideAttack_same_site ligands nu₁ nu₂ pos

example :
    cipConfig ligandPriority (backsideAttack (backsideAttack chiralCHBrClF "N3" 0) "I" 0) = .R :=
  double_sn2_ngp_retains_R

-- 5. Iterated 3-step backside attack sequence ends in (S)
example :
    cipConfig ligandPriority
      (iteratedBacksideAttack chiralCHBrClF [("N3", 0), ("OAc", 0), ("I", 0)]) = .S := by
  decide

end StereochemDemo
