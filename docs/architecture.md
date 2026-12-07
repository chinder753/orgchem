# 架构设计说明（Architecture）

## 1. 设计哲学与形式化边界

有机化学包含三个截然不同的层面：
1. **离散拓扑与组合结构**（分子连接图、同构等价、价键/电荷守恒、轨道对称性奇偶性、CIP 优先树）；
2. **带前提条件的经验规则**（保护基正交性、官能团兼容性、Baldwin 成环倾向、马氏/共振稳定性偏序）；
3. **连续物理量与动力学**（溶剂介电常数、三维范德华位阻、过渡态活化能差 $\Delta\Delta G^\ddagger$）。

`orgchem` 明确聚焦于前两层，定位为**纯定性、带显式前提的形式化化学推理内核（Formal Chemistry Kernel）**，而非试图替代 DFT 或分子力学的“虚拟烧瓶”。

## 2. 六层系统架构

```mermaid
flowchart TD
    L1["L1 分子表示与合法性<br/>Molecule.lean / IHD.lean"] --> L2["L2 子图匹配、CIP 与对称性<br/>Substructure.lean / Symmetry.lean / CIP.lean"]
    L2 --> L3["L3 基元箭推法、共振与立体<br/>ArrowPush.lean / Resonance.lean / Stereochem.lean"]
    L1 --> L4["L4 不变量与元理论<br/>Redox.lean / MassSpec.lean<br/>Pericyclic.lean / Aromaticity.lean"]
    L2 --> L5["L5 条件规则、偏序与合成规划<br/>Grignard.lean / ProtectingGroups.lean<br/>QualitativeOrder.lean / Baldwin.lean / Retrosynthesis.lean"]
    L3 --> L5
    L4 --> L5
    L5 --> L6["L6 SMILES 立体宏、策略与 CLI<br/>Smiles.lean / Tactics.lean / Main.lean"]
```

- **L1 分子表示层**：基于 `List Atom` 与 `List Bond` 构建带标号的有限图，避免引入 Mathlib 重型依赖，确保任意小分子价键检查均可由内核 `decide` 自动判定。
- **L2 对称、CIP 与匹配层**：提供可判定的官能团子图匹配、按 CIP 序列规则的广度优先原子序数比较（含重键虚原子展开），并通过重原子骨架折叠（将末端氢原子吸收为重原子的 `hCount` 不变量）大幅压缩自同构回溯搜索空间。
- **L3 反应重写与立体层**：将弯曲箭头建模为原子级状态转移 `ArrowStep`，把四面体立体反转抽象为 `Orientation.flip` 代数群作用。
- **L4 不变量与元理论层**：以全称量化定理的形式研究化学理论本身（如 Woodward-Hoffmann 与 Dewar-Zimmerman 的逻辑等价性、氧化还原中性反应库的全局不可达性）。
- **L5 安全规则与规划层**：所有经验化学规则均编码为**显式假设**、**正交兼容性矩阵**或**偏序集（Poset）**，决不使用全局 `axiom`；`Retrosynthesis.lean` 在正交矩阵约束下做可验证 BFS 搜索。
- **L6 工具链与外部接口层**：提供编译期 `mol!"..."` 宏、`parseSmilesStereo`（支持 `@`/`@@` 与 `/`/`\`）、`chem_valid` 策略、`diagnoseInvalidMolecule` 诊断器以及 `check-smiles` / `check-smiles-json` CLI 子命令。

## 3. 关键工程决策

### 3.1 避免“逻辑爆炸”的两种建模机制

1. **带类型前提的反应函数**：如 [`applyMethylGrignard`](../Orgchem/Reactions/Grignard.lean) 将 `_hNoAcidic : ¬ m.HasAcidicProton` 作为参数类型约束，使未保护羟基底物在类型系统层面无法通过编译。
2. **偏序集与诚实的 `Incomparable`**：在 [`QualitativeOrder.lean`](../Orgchem/QualitativeOrder.lean) 中，当超共轭取代度与 $\pi$ 共轭数量发生竞争（如 `tertiaryCation` 对比 `primaryAllylicCation`）时，系统返回 `.incomparable`，既保持跨任意单调能量曲面的证明鲁棒性，又不强行给出武断结论。

### 3.2 面向内核归约的可判定性设计

在 Lean 4 中，`by decide` 和 `rfl` 依赖内核（kernel）对表达式的直接归约：

- **结构递归替代良基递归**：[`heavyAutomorphisms`](../Orgchem/Symmetry.lean) 与 [`planSynthesisRoute`](../Orgchem/Retrosynthesis.lean) 使用显式 `fuel : Nat` 的结构递归，避免 `termination_by` 生成不透明的 `WellFounded.fix` 导致 `decide` 卡住。
- **结构化错误代替内核字符串拼接**：[`auditRoute`](../Orgchem/ProtectingGroups.lean) 返回纯代数类型 `Except AuditFailure SynthesisState`，将字符串格式化 `AuditFailure.message` 延后到展示层，从而避免 `by decide` 在内核展开 `s!"..."` UTF-8 拼接时触发递归深度上限。

### 3.3 芳香 SMILES Kekulé 化与离域共振等价

[`parseSmiles`](../Orgchem/Smiles.lean) 通过 `applyKekule` 对小写芳香原子（`c`/`n`/`o`/`s`、`[nH]`）执行完美匹配回溯，生成符合八隅体规则的交替单双键图，同时 [`Symmetry.lean`](../Orgchem/Symmetry.lean) 提供了两套对称性视图：

- **局域化 Kekulé 视图（`carbon13NMRSignals`）**：在单一 Kekulé 结构下，苯（`mol!"c1ccccc1"`）仍保持 1 组碳谱信号，而吡啶（`mol!"c1ccncc1"`）因 `C=N` 与 `C-N` 键级不对称会产生 5 组局域碳类。
- **共振平均离域视图（`delocalizedCarbon13NMRSignals`）**：通过 `aromaticEdges` 自动识别 5 元（含孤对电子杂原子）和 6 元（交替单双键）芳香环，为环键赋予统一的共振键级 `15`（1.5 级键），从而精确恢复吡啶（3 组）、苯酚（4 组）、吡咯（2 组）和甲苯（5 组）的真实 $^{13}\text{C}$ NMR 化学等价信号数。
