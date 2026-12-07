# 定理与规则目录（Theorems & Rules Reference）

全仓所有定理均在纯 Lean 4 中完成机器验证，**零 `sorry`**。

## 1. 分子图、价键与守恒律（`Orgchem.Molecule`）

文件：[`Orgchem/Molecule.lean`](../Orgchem/Molecule.lean)

| 名称 | 类型/陈述要点 | 化学含义 |
| :--- | :--- | :--- |
| `ValidMolecule` | 合法端点 ∧ 无重边 ∧ 形式电荷一致 ∧ 价层上限 | 可判定（`by decide`）的分子结构与电子合法性谓词 |
| `handshaking_lemma` | $\sum_i \text{bondOrderSum}(i) = 2 \cdot \text{totalBondOrder}$ | 分子图所有原子的成键键级之和等于总键级数的 2 倍 |
| `totalElectrons_eq_valence_minus_charge` | $\text{totalElectrons} = \text{totalNeutralValence} - \text{netCharge}$ | 合法分子的总价电子数守恒定律 |
| `even_valence_minus_charge` | $(\text{totalNeutralValence} - \text{netCharge}) \bmod 2 = 0$ | 闭壳分子的偶电子推论 |

## 2. 官能团子图匹配（`Orgchem.Substructure`）

文件：[`Orgchem/Substructure.lean`](../Orgchem/Substructure.lean)

| 名称 | 类型/陈述要点 | 化学含义 |
| :--- | :--- | :--- |
| `IsHydroxylAt` / `IsAcidicProtonAt` / `IsKetoneCarbonylAt` / `IsSilylEtherAt` | 可判定布尔谓词包装 | 识别醇羟基、活泼氢（`O-H`/`N-H`/`S-H`/端炔）、酮羰基与硅醚保护基 |
| `isHydroxylAt_implies_acidicProton` | `IsHydroxylAt m o h → IsAcidicProtonAt m o h` | 醇羟基必定属于格氏不兼容活泼氢 |
| `findAcidicProtons_nonempty_iff` | `!(findAcidicProtons m).isEmpty = true ↔ m.HasAcidicProton` | 诊断位点扫描的完备性与正确性证明 |

## 3. 箭推法与反应机理守恒（`Orgchem.ArrowPush`）

文件：[`Orgchem/ArrowPush.lean`](../Orgchem/ArrowPush.lean)

| 名称 | 陈述要点 | 化学含义 |
| :--- | :--- | :--- |
| `lonePairToBond` / `bondToLonePair` / `concertedPush` | 原子级弯曲箭头重写，内置 `ValidMolecule` 校验 | 孤对电子成键、断键为孤对电子、协同双箭头推动 |
| `ArrowStep.preserves_elements` / `Mechanism.preserves_elements` | `m'.atoms.map (·.elem) = m.atoms.map (·.elem)` | 任意步数机理均严格保持原子与元素守恒 |
| `ArrowStep.preserves_netCharge` / `Mechanism.preserves_netCharge` | `m'.netCharge = m.netCharge` | 反应前后净电荷严格守恒 |
| `ArrowStep.preserves_totalElectrons` / `Mechanism.preserves_totalElectrons` | `m'.totalElectrons = m.totalElectrons` | 总价电子数严格守恒 |
| `ArrowStep.valid_target` / `Mechanism.preserves_valid` | `m'.ValidMolecule` | 合法分子经合法箭推机理后仍保持价键合法 |

## 4. 格式试剂防误伤检查（`Orgchem.Reactions.Grignard`）

文件：[`Orgchem/Reactions/Grignard.lean`](../Orgchem/Reactions/Grignard.lean)

| 名称 | 说明 |
| :--- | :--- |
| `checkGrignardCompatibility_compatible_iff` | `checkGrignardCompatibility m = .compatible ↔ ¬ m.HasAcidicProton` |
| `applyMethylGrignard` | 需要显式证明 `_hNoAcidic : ¬ m.HasAcidicProton` 的类型安全格式试剂加成 |
| `direct_grignard_on_hydroxyKetone_impossible` | 证明未保护 4-羟基-2-丁酮无法满足 `¬ HasAcidicProton` 前提 |
| `grignardAttack_step` | 使用 `concertedPush` 形式化验证甲基碳负离子进攻受保护酮羰基生成醇盐中间体 |

## 5. 周环反应元理论（`Orgchem.Pericyclic`）

文件：[`Orgchem/Pericyclic.lean`](../Orgchem/Pericyclic.lean)

| 名称 | 陈述要点 | 化学含义 |
| :--- | :--- | :--- |
| `woodwardHoffmann_iff_dewarZimmerman` | `woodwardHoffmannAllowed n act rot ↔ dewarZimmermanAllowed n act rot` | 对任意 $2n\;\pi$ 体系，前线轨道法与过渡态芳香性法则完全等价 |
| `electrocyclic_unique_rotation` | 允许的旋转模式唯一 | 给定 $\pi$ 电子数与条件（热/光），顺/对旋模式至多一种成立 |
| `thermal_photochemical_opposite` | 热反应允许 ↔ 光反应禁阻 | 光/热活化对电环化立体选择性的严格反转 |
| `diels_alder_4plus2_thermal_allowed` 等 | `[4+2]` 热允许、`[2+2]` 热禁阻/光允许、$4\pi/6\pi/8\pi$ 示例 | 经典周环反应的编译期证明 |

## 6. 氧化态不变量与不可达性（`Orgchem.Redox`）

文件：[`Orgchem/Redox.lean`](../Orgchem/Redox.lean)

| 名称 | 陈述要点 | 化学含义 |
| :--- | :--- | :--- |
| `bondOxContrib_antisymm` | `bondOxContrib e1 e2 ord + bondOxContrib e2 e1 ord = 0` | 键级电负性电子分配的反对称性 |
| `totalOxidationState_eq_netCharge` | `m.totalOxidationState = m.netCharge` | 全分子所有原子氧化态之和等于净电荷 |
| `redoxNeutral_preserves_carbonOxidationState` | 中性反应库下碳氧化态守恒 | 仅靠非氧化还原反应无法改变碳总氧化态 |
| `redoxNeutral_unreachable` | `m₁.carbonOxidationState ≠ m₂.carbonOxidationState → ¬ Reachable Lib m₁ m₂` | 证明特定转化路线在氧化还原中性试剂库下绝对不可达 |

## 7. 定性偏序集推理（`Orgchem.QualitativeOrder`）

文件：[`Orgchem/QualitativeOrder.lean`](../Orgchem/QualitativeOrder.lean)

| 名称 | 说明 |
| :--- | :--- |
| `le_refl` / `le_trans` / `le_antisymm_features` | 碳正离子 `(degree, resonanceCount)` 稳定性的偏序性质 |
| `compareCarbocations_eq_*` | 四分支分类器（`less` / `equal` / `greater` / `incomparable`）的可靠性定理 |
| `le_iff_forall_monotone_energy` | `a.le b ↔ ∀ E, IsMonotoneEnergy E → E b ≤ E a` | 偏序成立与全单调能量曲面稳定的充要刻画（反方向由指示能量构造见证） |
| `incomparable_witness_reversal` | 不可比对存在排序相反的合法单调能量函数 | 证明拒绝武断排序具有严格的非保守性 |
| `primary_lt_tertiary` / `secondary_lt_secondaryAllylic` | 马氏趋势与共轭稳定趋势的严格偏序证明 |
| `tertiary_incomparable_primaryAllylic` | 叔碳正离子 vs 伯烯丙基碳正离子的诚实不可比判定 |

## 8. 分子图同构与 $^{13}\text{C}$ NMR（`Orgchem.Symmetry`）

文件：[`Orgchem/Symmetry.lean`](../Orgchem/Symmetry.lean)

| 名称 | 说明 |
| :--- | :--- |
| `MolEquiv.refl` / `MolEquiv.symm` / `MolEquiv.trans` | 显式分子图同构 `MolIso` 构成等价关系 |
| `heavyAutomorphisms` / `carbon13NMRSignals` | 重原子骨架局域自同构搜索与碳原子等价轨道计数 |
| `aromaticEdges` / `delocalizedAutomorphisms` / `delocalizedCarbon13NMRSignals` | 复用去重环扫描识别 5–7 与稠环 9/10 元 $4k+2$ 芳香环并赋予共振平均键级与电荷，精确计算苯/$\text{Cp}^-$/䓬（1）、吡咯（2）、吡啶/萘（3）、苯酚（4）、甲苯（5）的 $^{13}\text{C}$ NMR 信号数 |
| `filterByCarbon13NMR` | 基于 $^{13}\text{C}$ NMR 信号组数筛选唯一异构体（如在 $\text{C}_5\text{H}_{10}\text{O}$ 酮类中唯一锁定 `3-pentanone`） |

## 9. 立体化学、CIP 规则与 SMILES 立体解析（`Orgchem.Stereochem`, `Orgchem.CIP`, `Orgchem.Smiles`）

文件：[`Orgchem/Stereochem.lean`](../Orgchem/Stereochem.lean)、[`Orgchem/CIP.lean`](../Orgchem/CIP.lean)、[`Orgchem/Smiles.lean`](../Orgchem/Smiles.lean)

| 名称 | 说明 |
| :--- | :--- |
| `descInversions4_swap_parity` | 任意 $S_4$ 对换严格反转四配体逆序数奇偶性 | 手性绝对构型切换的群论基础 |
| `backsideAttack_inverts_cipConfig` | 保持相对 CIP 排序的 `backsideAttack` 必反转 `cipConfig` | 由四配体对换与 CIP 优先规则推出瓦尔登翻转（而非硬编码 `.flip`） |
| `double_backsideAttack_same_site` | 同一位点连续两次背面进攻严格恢复 3D 旁观基团位置 | 不依赖优先序的邻基参与（NGP）双翻转几何恢复定理 |
| `single_sn2_thiolate_retains_R_label` | `SH⁻` 进攻 `(R)-CHBrClF` 物理翻转但 CIP 标号保持 `(R)` | 刻画亲核试剂优先级变化导致的经典表观构型保留反例 |
| `lexCmpNat_self` / `cipCompare_self` / `cipCompare_antisymm` | 逐层广度优先 CIP 优先比较（含重键虚原子展开）的自反性与反对称性证明 |
| `isChiralCenterByCIP` / `findChiralCenters` | 自动判定四配位原子四个取代基是否在 CIP 下两两严格不等 |
| `parseSmilesStereo` / `inferEZBonds` / `inferRSConfigs` | 解析 SMILES `@`/`@@` 与 `/` `\`，并直接结合 `cipCompare` 推导出手性中心 `(R)`/`(S)` 与双键 `(E)`/`(Z)` 绝对构型 |

## 10. 保护基正交性与可验证合成规划（`Orgchem.ProtectingGroups`, `Orgchem.Retrosynthesis`）

文件：[`Orgchem/ProtectingGroups.lean`](../Orgchem/ProtectingGroups.lean)、[`Orgchem/Retrosynthesis.lean`](../Orgchem/Retrosynthesis.lean)

| 名称 | 说明 |
| :--- | :--- |
| `tbaf_orthogonal_to_bnEther` / `h2PdC_orthogonal_to_tbsEther` / `aqAcid_orthogonal_to_bnEther` | 硅醚、苄醚、缩醛之间关键正交脱保护定理 |
| `naBH4_chemoselective_ketone_over_ester` | `NaBH4` 对酮与酯的化学选择性 |
| `auditStepAt` / `auditRoute` | 检查目标位点反应性与其余位点兼容性，定位错误步号与原因 `AuditFailure` |
| `planSynthesisRoute` | 在兼容性矩阵约束下自动执行 BFS 搜索最短有效合成路线 |
| `planSynthesisRoute_sound` | 基于 BFS 队列不变量（`auditRoute_snoc`）直接证明搜索结果必通过 `auditRoute` |

## 11. 不饱和度与 Baldwin 成环（`Orgchem.IHD`, `Orgchem.Baldwin`）

文件：[`Orgchem/IHD.lean`](../Orgchem/IHD.lean)、[`Orgchem/Baldwin.lean`](../Orgchem/Baldwin.lean)

| 名称 | 说明 |
| :--- | :--- |
| `totalBondOrder_eq_bonds_plus_pi` | 总键级 = 边数 + $\pi$ 键数 |
| `ihd2_eq_twice_rings_plus_pi` | $2\cdot\text{IHD} = 2(|E| - |V| + 1 + \pi)$，连通分子即 $\text{IHD} = \text{环数} + \pi$ |
| `five_exo_trig_favored` / `five_endo_trig_disfavored` / `six_endo_trig_favored` 等 | Baldwin 3–7 元环关环倾向判定 |

## 12. 质谱氮律与共振等价（`Orgchem.MassSpec`, `Orgchem.Resonance`）

文件：[`Orgchem/MassSpec.lean`](../Orgchem/MassSpec.lean)、[`Orgchem/Resonance.lean`](../Orgchem/Resonance.lean)

| 名称 | 说明 |
| :--- | :--- |
| `element_mass_valence_parity` | 对全有机元素集证明 `(nominalMass + valenceElectrons) % 2 = 1 ↔ elem == .N` |
| `nitrogen_rule` / `nitrogen_rule_odd_iff` | 中性合法分子满足 `m.nominalMass % 2 = m.countElement .N % 2`（氮律全元素证明） |
| `SameSigmaSkeleton` / `ResonanceEquiv` | 共振结构间的 $\sigma$ 骨架不变与电子离域等价关系 |
| `ResonanceEquiv.preserves_*` / `formate_resonance_equiv` | 共振等价保持元素、净电荷、总电子数与 $\sigma$ 骨架；证明甲酸根 `[O-]C=O ↔ O=C[O-]` 等价 |

## 13. 图上 Hückel 与 Baird 芳香性（`Orgchem.Aromaticity`）

文件：[`Orgchem/Aromaticity.lean`](../Orgchem/Aromaticity.lean)

| 名称 | 说明 |
| :--- | :--- |
| `huckelClass` / `bairdClass` | 基态 Hückel（$4n+2$ 芳香 / $4n$ 反芳香）与激发态 Baird 反转规则 |
| `huckel_baird_duality` | 对任意正 $\pi$ 电子数证明 Hückel 与 Baird 芳香性/反芳香性严格对偶 |
| `ringPiElectronCounts` | 直接从分子图扫描 4–7 元及 9–10 元稠环共轭环（含碳负离子孤对、杂原子孤对与空 $p$ 轨道碳正离子）计数 $\pi$ 电子 |
| `classifyAromaticity` / `classifyBairdAromaticity` | 自动判定苯、吡啶、吡咯、$\text{Cp}^-$、䓬阳离子（$6\pi$）、萘/吲哚（$10\pi$ 芳香），环丁二烯（基态反芳香 / Baird 芳香）与环戊二烯（非芳香） |
