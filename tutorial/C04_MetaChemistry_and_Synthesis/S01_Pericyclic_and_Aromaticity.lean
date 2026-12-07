import Orgchem

/-!
# 第 4 章第 1 节：周环反应元理论与分子图 Hückel/Baird 芳香性

本节展示：
1. Woodward-Hoffmann 与 Dewar-Zimmerman 选择定则的逻辑同构证明；
2. 直接从真实分子图自动识别共轭环系并判定 Hückel / Baird 芳香性。
-/

namespace Tutorial.C04.S01

open Orgchem
open Orgchem.Pericyclic
open Orgchem.Aromaticity

-- 电环化两套理论的等价性定理（对所有 π 电子对数、热/光条件与旋转方向成立）
theorem pericyclic_equiv (n : Nat) (act : Activation) (rot : Rotation) :
    woodwardHoffmannAllowed n act rot ↔ dewarZimmermanAllowed n act rot :=
  woodwardHoffmann_iff_dewarZimmerman n act rot

-- Hückel（4n+2 芳香）与 Baird 激发态（4n 芳香）对偶定理
theorem aromatic_duality (e : Nat) (hPos : e > 0) :
    (huckelClass e = .aromatic ↔ bairdClass e = .antiaromatic) ∧
    (huckelClass e = .antiaromatic ↔ bairdClass e = .aromatic) :=
  huckel_baird_duality e hPos

-- 从分子图直接分类：环戊二烯负离子（6π）与䓬阳离子（6π）为芳香性，环丁二烯（4π）为反芳香性
theorem cp_anion_aromatic   : classifyAromaticity (mol!"C1=C[CH-]C=C1") = .aromatic := by decide
theorem tropylium_aromatic  : classifyAromaticity (mol!"C1=CC=C[CH+]C=C1") = .aromatic := by decide
theorem cbd_antiaromatic    : classifyAromaticity (mol!"C1=CC=C1") = .antiaromatic := by decide
theorem cbd_baird_aromatic  : classifyBairdAromaticity (mol!"C1=CC=C1") = .aromatic := by decide

end Tutorial.C04.S01
