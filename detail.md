# 《广义黎曼猜想的 Lean 证明》逐引理详解

### ——基于 `lsernau/grh-lean` 精简版（`grh-compact`）代码的形式化证明导读

---

> **关于本文**
>
> 这份文档逐条讲解 `grh-lean` 精简版（`grh-compact/`）里真实存在的 Lean 引理：每条给出**精确陈述、数学直觉、证明骨架、依赖关系、在整条证明链中的位置**。所有引理名、类型、行号、docstring 均来自代码本身，未编造数学结论；对数学背景的说明只做"代码注释指向哪里"的忠实转述。
>
> **重要边界（务必先读）**：这是对一份**形式化证明**的解读，不是一篇独立的数学论文。项目自身的 README 明确写着："proofs are written to be short, not to be easy to read"，并且 "only machine-checked; no mathematician has read the proof; there is no accompanying paper"。本文试图在代码与人类可读的数学叙述之间架桥，但它不是、也不能替代数学共同体对证明的审阅。
>
> **固定版本**：Lean v4.35.0；Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`。本文对应的代码已在本机完整编译通过（9843 jobs，0 错误），且五个定理的公理审计结果为 `[propext, Classical.choice, Quot.sound]`。
>
> **术语约定**：下文 `P : Parameters`、`D : Data P`；省略 `New.` 前缀时均在 `New` 命名空间。`ℂ` 复数，`s.re` 实部，`ζ` 为 Riemann zeta，`L(s,χ)` 为 Dirichlet L 函数。

---

## 目录

- [第 0 章　导论：定理、方法、信任边界](#第-0-章导论定理方法信任边界)
- [第 1 章　尺度系统与数据构造](#第-1-章尺度系统与数据构造)
- [第 2 章　几何图像：columns、rows、theta lift 与夹逼](#第-2-章几何图像columnsrows theta-lift-与夹逼)
- [第 3 章　定理 A：短形式（short forms）](#第-3-章定理-a短形式short-forms)
- [第 4 章　定理 B：足够的形式（enough forms）](#第-4-章定理-b足够的形式enough-forms)
- [第 5 章　定理 C：整形式很长（integral forms are long）](#第-5-章定理-c整形式很长integral-forms-are-long)
- [第 6 章　主不等式 (⋆)：三条线的合流](#第-6-章主不等式-三条线的合流)
- [第 7 章　单侧界：选取第二尺度](#第-7-章单侧界选取第二尺度)
- [第 8 章　Landau 判别：从单侧界到无零点半平面](#第-8-章landau-判别从单侧界到无零点半平面)
- [第 9 章　收尾：GRH、RH 与零点落线](#第-9-章收尾grhrh-与零点落线)
- [第 10 章　公理、可信性与文献对应](#第-10-章公理可信性与文献对应)
- [附录 A　核心引理总表](#附录-a核心引理总表)
- [附录 B　符号与字母表](#附录-b符号与字母表)

---

# 第 0 章　导论：定理、方法、信任边界

## 0.1 这份证明证明了什么

仓库 `lsernau/grh-lean` 包含同一结论的两个版本：可读版 `grh/`（约 30 万行）与精简版 `grh-compact/`（约 7.6 万行，本文对象）。证明归功于 **Levent Alpöge**（与 Claude 合作），Lean 文本由 Claude 撰写，是对 [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf) 所载证明的短版重写：方法相同，部分步骤改用别的论证，背景材料多从原版移植后重写。

`src/Statements.lean` 只有 16 行，它**只 import Mathlib**，用 Mathlib 自带的定义精确陈述了四个命题；`src/Main.lean` 给出五个定理（第 1 个直接用 Mathlib 的 `RiemannHypothesis`，第 5 个是第 4 个的本原特例）。五个定理如下。

**定理 1（`riemannHypothesis : RiemannHypothesis`，Mathlib 定义）。**
对任意 `s ∈ ℂ`，若 `ζ(s) = 0`，且 `s` 不是平凡零点 `-2, -4, -6, …`（即不存在 `n : ℕ` 使 `s = -2(n+1)`），且 `s ≠ 1`，则 `Re(s) = 1/2`。

**定理 2（`riemannZeta_eq_zero_re : RiemannZetaZerosOnLine`）。**
写一个 `ZerosOnLine` 谓词：`∀ s, ζ(s)=0 → ¬∃ n, s=-2(n+1) → s≠1 → s.re=1/2`。与定理 1 数学上同一陈述，仅把 `n+1` 的强转写法展开，故证明项就是 `riemannHypothesis`。

**定理 3（`LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`）。**
对任意 `N ≥ 1`、任意 Dirichlet 特征 `χ mod N`、任意 `s ∈ ℂ`：若 `Re(s) > 1/2` 且 `(χ ≠ 1 ∨ s ≠ 1)`，则 `L(s, χ) ≠ 0`。即：所有 Dirichlet L 函数在 `Re(s) > 1/2` 无零点，唯一例外是主特征在 `s=1` 的极点。**这是整个论证的核心中间结论，代码里叫 `New.grh`。**

**定理 4（`LFunction_eq_zero_re : DirichletLZerosOnLine`）。**
对任意 `N ≥ 1`、任意 `χ mod N`、`s`：若 `0 < Re(s) < 1` 且 `L(s,χ)=0`，则 `Re(s) = 1/2`。由定理 3 经函数方程推出，覆盖所有特征（本原与非本原）。

**定理 5（`LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine`）。**
定理 4 限制到本原特征 `χ.IsPrimitive` 的特例；证明只是丢弃该假设后调用定理 4。

**覆盖范围与界限**：所有 `N ≥ 1`、所有特征都被覆盖；后三条对 `Re s ≤ 0` 的零点不作任何断言。

## 0.2 证明的总路线

整个证明是一条自底向上的长链，可以压缩成下面这张依赖图（节点均为真实引理）：

```
 [Mathlib] ζ、L(s,χ)、Γ、完备化 L 函数、类域论等
      │
      ├── src/Lib（573 文件，纯背景，不 import src/New）
      │     函数方程 / Landau 引理 / Chowla–Selberg / Siegel–Weil / Shimura / Galois 表示 …
      │
      └── src/New（219 文件，论证本身）
            定理 A: short_forms       ┐
            定理 B: enough_forms      ├─→ exists_family_covolumeSq_le ─┐
            定理 C: integral_forms_long ───────────────────────────────┤
                                                                       ▼
            exists_data ──────────────────────────────────────★ star_inequality (⋆)
            IsPolar.exists_window_sub_mul_le ──────────────────────────┤
                                                                       ▼
                                                    eventually_primeError_le_rpow
                                                                       │  （单侧界）
            entireL_ne_zero_of_primeError_le（Landau 判别）─────────────┤
                                                                       ▼
                                                            ★ New.grh（Re s>1/2 无零点）
                                    ┌──────────────────────────────────┼──────────────────┐
                                    ▼                                  ▼                  ▼
                     New.zeta_zeros_on_line              New.zeros_on_line       （定理 3 直接）
                      + 函数方程(ζ)                       + 函数方程(L)                │
                                    ▼                                  ▼                  │
                      riemannHypothesis（定理 1）        LFunction_eq_zero_re（定理 4）│
                                    ▼                                  ▼                  │
                      riemannZeta_eq_zero_re（定理 2）   LFunction_eq_zero_re_of_isPrimitive（定理 5）
```

一句话概括方法：这是 **Gelfond–Schnirelman 型**的素数求和反证法。若 L 函数在 `Re s > 1/2` 有零点，则加权非分裂素数之和 `R_{N₀}(x)` 会系统性地偏向一侧；而通过在一族 theta 提升上"夹逼同一个余体积"，可以证明 `R_{N₀}(x)` 满足一个过强的单侧上界 `≤ x^{-1/2+ε}`；Landau 型判别把这种单侧界转成"无零点半平面"，与假设矛盾。

`New/Main.lean` 开头注释把这条路线写得非常清楚（原文要点）：

> 加权非分裂素数的不等式 (⋆)：对 admissible data，乘积公式与扭曲体积的高度界表明，在 `x` 处的加权计数归一化误差，减去 `x₁` 处的，再加上一个权重乘以 `x₁` 处所有类的误差，至多为 `x^(−1/2+O(ε))`；恰当选取 `x₁` 得到单侧界 `x^(8ε−1/2)`。
> 没有 Dirichlet L 函数在 `Re s > 1/2` 为零：对任意模、任意特征，`L(s,χ) ≠ 0`，故由函数方程 ζ 与所有 Dirichlet L 函数的非平凡零点落在 `Re s = 1/2`。

## 0.3 如何"信任"以及本文的定位

项目的信任声明非常克制，值得原样传达：

- 要信任结果，只需读 `Statements.lean`（只 import Mathlib）、`Main.lean` 的五个定理、以及 `#print axioms` 的公理清单，然后构建/重放；其余所有定义只出现在证明内部。
- **Lean 不检查注释，也不检查 GUIDE**。它只验证证明项的类型正确。
- `Challenge.lean` 用 `sorry` 重述同样五个定理，`comparator.json` 配置 Comparator 工具做独立比对；README 记载已在 Linux + v4.35.0 上运行通过（本机因条件限制未重放 Comparator，但五个定理的公理审计已在本机完成）。
- 结论的可信性边界：只依赖 `propext`、`Classical.choice`、`Quot.sound`，无 `sorry`、无自定义公理；但"没有数学家通读，没有配套论文"。

**本文做什么**：把代码里"写得很短"的证明，逐引理展开成带直觉和骨架的中文叙述，让读者能沿着一条明确的路径读懂证明结构。**本文不做什么**：不声称独立验证了数学内容（那是 Lean 内核做的事），不填补代码注释中没有的数学细节，不把"Related work"当作证明依据。

接下来，第 1 章先建立整份证明的"坐标系统"——尺度与数据；第 2 章给出几何图像；之后按 A → B → C → ⋆ → 单侧界 → Landau → GRH → RH 的顺序逐条展开。

---

# 第 1 章　尺度系统与数据构造

> 本章对应 `src/New/Data/Different.lean`、`AdmissibleData.lean`、`Magnitudes.lean`、`DataExist.lean`。素材经核对：精简版**没有**独立的 `Parameters.lean`，`Parameters` 结构定义在 `Data/Different.lean:21–28`。

## 1.1 固定参数 `Parameters`（`Data/Different.lean:21–28`）

```lean
structure Parameters where
  (N₀ d : ℕ)
  dvd_N₀ : 18480 ∣ N₀
  d_prime : d.Prime
  d_congr : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1
```

- **直觉**：`N₀` 是 `18480 = 16·3·5·7·11` 的正倍数；`d` 是素数，且 `d ≡ N₀/2 − 1 (mod N₀)`。代码把同余写成"`N₀ ∣ 2(d+1)` 但 `N₀ ∤ d+1`"——因 `N₀` 为偶数，这正是半模 `N₀/2` 的写法。
- **隐含的商 `q`**：`N₀ = 18480·q`，`q` 由 `dvd_N₀` 隐性给出，不是结构字段（`New/Main.lean:177` 注释用到）。
- **关键推论**（同文件）：
  - `instance : NeZero P.N₀`（`N₀ ≠ 0`）；
  - `instHeegD : PrimeSevenModEight P.d`：由 `d` 素数与同余条件推出 `d ≡ 7 (mod 8)`——这是后面 Landau 链需要 `d % 8 = 7` 的来源；
  - `lt_d : 64 < P.d`；`thirteen_le_of_chiK_ne_one`：不分分裂的小素数 ≥ 13；
  - `K := QuadField P.d = ℚ(√−d)`（更准确地 `ℚ(i√d)`）。
- **作用**：全部数值参数的源头。`E = K(ζ_{N₁})`、tower 次数、`N₀` 的素因子分裂性质都只依赖 `P`。

## 1.2 数据记录 `Data P` 与尺度层次

`D : Data P` 是一次"实验设置"：给定大参数 `x`，选出一组满足严格幂次关系的对象和尺度。核心尺度（`New/Main.lean:88–106` 与完整版 `GUIDE.md` §3）：

| 量 | 含义 | 量级 |
|---|---|---|
| `x` | 要界定 `R_{N₀}` 的点 | → ∞ |
| `log b, x₁, b` | 第二、第三尺度 | `(log b)^100 ≤ x`，`x^{10⁶} ≤ x₁`，`x₁^{10⁶} ≤ b` |
| `m` | theta 提升个数（2 的幂） | `[√x, 2√x]`；节省 `x^{-1/2}` 即 `1/m` |
| `r, k` | rows / columns 的秩 | `r ∈ [x⁵, 3x⁵]`，`r+1 = k+m`（`k = r+1−m`） |
| `t` | 秩增长的步长 | `t = 5r`，`n_j = k + j(t+1)` |
| `f` | `E` 的无限位个数 | `f = φ(N₀)·#tops`，`#tops ∈ [x¹¹, x¹¹(log b)^{1/5}]` |
| `a` | a-位处导数阶（长阶） | `a ≈ x·b`（`N₁` 的倍数） |
| `g = gProd` | 两个素数之积（rows 的水平） | `[b²⁰, b²²]` |
| `N` | 水平素数（columns 的水平） | `log N ≈ m log b`，落在 `logLevelTarget` 上方 `√log b` 的窗口 |
| `budget = 𝓑` | 误差预算 | `f·a·(log b)³`；误差单位 `L = f·a·(log b)⁴` |

`exists_data`（`Data/DataExist.lean`）断言：对每个足够大的 `x`，存在满足全部约束的 `D`；具体地取 `log b = x^ε`、`x₁ = exp(x^{ε/6})` 的量级（`0 < ε < 1/100`）。这是纯数论/工程性的"选参数"引理，把所有幂次余量一次性备齐。

## 1.3 核心机制：`HasLogBound`——按对数指数比较单项式

这是贯穿全证明的**误差记账系统**，值得单独讲清楚（`Data/Magnitudes.lean`；完整版 `GUIDE.md:129`）。

类 `D.HasLogBound u F l` 的含义：若条件 `u` 为真，则 `|F| ≤ exp(l)`；若 `u` 为假，则 `exp(l) ≤ F`。其中 `F` 是由 `x, x₁, b, log b, log x₁, log log b, P.c` 等构成的单项式，`l` 是它的"对数指数"。

- **实例搜索代替手写不等式**：`l` 是输出参数，Lean 的实例搜索从 `F` 的形状机械地算出指数。乘法 → 指数相加；加法 → 取最大（上界情形再加 1）。
- **`D.le_of_hasLogBound : F ≤ G`**：找出 `F` 的上指数与 `G` 的下指数，交给 `grind` 用尺度不等式（`scale_inequalities`）做线性比较。于是"`b² x⁹⁹ ≤ f a log⁵ b`"这类繁琐估计变成一行 `exact D.le_of_hasLogBound`。
- **为什么重要**：整份证明的误差控制都被压缩进这套机制——指数 `99`、`999` 都是刻意留的松弛量（"every power of x that occurs is below b"）。读到 `D.le_of_hasLogBound` 时，你可以把它理解为"用尺度表自动验证这个幂次不等式成立"。

## 1.4 关键量定义（跨文件汇总）

| 量 | 定义位置 | 含义 |
|---|---|---|
| `D.dirCost`（记作 `𝖴`） | `AdmissibleData.lean:151` | 一个方向的花费 `∑_σ (jetSize − primeSum)`；所有 `σ` 求和 |
| `D.mainHeight = m·k·𝖴` | `ShortAndEnough.lean:32` | 主量 `h_main` |
| `D.mainAsk` | `ShortAndEnough.lean:36` | `a(log a − 1 − ℓ − w̄)`，素数求和的主项期望值；`ℓ = chowlaSelbergConst d`，`w̄ = (∑_τ log w(τ))/f` |
| `D.remainder` | `ShortAndEnough.lean:42` | `∑_{τ∈tops}(primeSum(a,τ) − mainAsk)`，即加权非分裂素数之和减期望值 |
| `D.budget` | `AdmissibleData.lean` | `f·a·(log b)³ = 𝓑` |
| `rowDim = finrank ℂ D.rows` | — | 目标空间维数（docstring 里写作 `D`） |
| `primeError d M x` | `PrimeError.lean:38` | `R_M(x) = ∑_{ν≤x} λ(ν)(1/ν − 1/x) − log x/φ(M) − Re(logDerivMean 1)` |
| `chowlaSelbergConst d` | `Lib/General/NumberTheory/QuadField.lean:35` | `γ − Re L′/L(1, (·/d))`，CM 周期常量 |

`tops`（a-位：`≡ 1 mod N₀` 的无限位）与 `thick`（b-位：`≡ −1 mod N₀` 的稀疏无限位）是 `E` 的无限位中满足特定同余条件的子集；`primeError` 的加权素数求和正是跑在这些位上。

---

# 第 2 章　几何图像：columns、rows、theta lift 与夹逼

> 本章对应 `New/Main.lean:27–39` 的 "The spine of the proof" 注释与完整版 `GUIDE.md` §1–2。

理解定理 A/B/C 之前，必须先看清这场"夹逼"的几何舞台。以下全部来自代码注释原文。

## 2.1 四个角色

- **columns（列）**：定酉群 `U(k)` 上的**代数模形式**（`D.Column`）。权重在 a-位为 `(a,0,…,0)`、其余为 0；水平在 chosen places 为主水平。
- **rows（行）**：不定酉群 `U(r)` 上的**尖形式**（`D.rows`），这是目标空间。水平只在 `g = g₀g₁` 上，在 `N` 与扭曲上无水平。
- **lifts（提升）**：theta lift，把列送到行。有 `m` 个（`m ∈ [√x,2√x]`），对应一串空间 `X₀ → X₁ → … → X_m`（定空间）与 `Y₀ → … → Y_m`（不定空间，秩 `r + jt`）。单个提升是 `W_j (r) → V_j (r+t)`。
- **tops / thick**：数域 `E = K(ζ)` 的无限位子集（见第 1 章）。

## 2.2 被夹逼的量

代码注释说："**One covolume is bounded from both sides.**" 设：

- `rowDim = dim(rows)`；
- `h_main = m·k·𝖴`；
- `rem = remainder`（素数之和减期望值）；
- `V` 使 `exp V` 界住一族提升在所有共轭处的平方余体积（`covolumeSq`）；
- `δ` 界住指数（`IndexLe`）。

那么（忽略误差时）核心夹逼是：

```
h_main  ≤  (V + 2δ) / rowDim  ≤  h_main − m·rem
```

- **左边**（定理 C，`integral_forms_long`）：整形式很长 ⇒ `rowDim·(h_main − 3L) ≤ V + 2δ`，给出 `h_main` 的下界；
- **右边**（定理 A+B，`exists_family_covolumeSq_le`）：短形式 + 足够多 ⇒ 存在一族 `(V+2δ)/rowDim ≤ h_main − m·rem + 误差`，给出上界。

两边一夹，`h_main` 消掉，剩下 `m·rem ≤ (误差)`，这就是主不等式 (⋆)。注释里的"什么在哪里抵消"表（第 6 章展开）说明：`𝖴`（作为 `h_main`）上下相消；`chowlaSelbergConst` 在周期 `bigOmega` 与 Stirling 公式中抵消；`m(w̄+G)` 在水平与 `m` 个 excess 间抵消；`log x, log x₁, −1−chowlaSelbergConst` 在素数求和与 `mainAsk` 间抵消。

## 2.3 两个关键恒等式（seesaw 与 exchange）

- **seesaw 恒等式**（`D.seesaw_identity`）：在分歧列上，`lowerChain ∘ (Poincaré 级数)` 等于某个常数 `c ≠ 0` 乘以 `compositeLift`。这是定理 A 中把"投影 Poincaré 级数"与"提升链"联系起来的桥梁，也是"可除性机器"的入口。
- **exchange 恒等式**（`Exchange.exchange_identity`）：对匹配的 ramified 数据，互补秩的两个酉群上的 theta 积分相等（差一个依赖于模与特征的常数 `c`，其 `‖c‖²` 是剩余基数与部分 L 值平方的固定倍数）。这是 Siegel–Weil 型的恒等式，支撑定理 C 的下界。

---

# 第 3 章　定理 A：短形式（short forms）

> 本章对应 `New/Endgame/ShortAndEnough.lean`、`New/Columns/`、`New/TwistedHecke/`、`New/Curve/`、`New/Seesaw/`。

**定理 A 的一句话**：存在一组"短"的分歧列形式，它们在所有共轭、所有平移下的提升范数都很小，且任何来自它们的小族的指数都可控。它是上界链的起点。

## 3.1 三个核心记号（`ShortAndEnough.lean:32–42`）

```lean
D.mainHeight := D.m * D.k * D.dirCost          -- h_main = m·k·𝖴
D.mainAsk    := D.a * (log D.a - 1 - chowlaSelbergConst P.d
                       - (∑ τ, (D.nominalWeight τ).log) / D.f)
D.remainder  := ∑ τ ∈ D.tops, (D.primeSum D.a τ - D.mainAsk)
```

直觉：`mainAsk` 是素数加权和的主项期望 `a(log a − 1 − ℓ − w̄)`；`remainder` 是实际和减期望，再对 tops 求和。

## 3.2 引理：`Data.heightPerRow_le`（`ShortAndEnough.lean:48–70`）——水平 N 支付 m 个 excess

**陈述**：`D.heightPerRow ≤ D.mainHeight − D.m·D.remainder + D.budget`。

**直觉**：这是定理 A 的"逐行高度上界"——每一行提升的高度主项 `h_main`，扣掉素数余项 `m·rem`，再加一个预算 `f a log³ b`。

**证明骨架**（四步）：
1. **Stirling**：用 `log_stirlingSeq'_antitone` 得 `log(a!) ≤ a log a − a + (1 + log a/2)`。
2. **excess**：展开 `jetSize`、`mainAsk`、`bigOmega`，证 `jetSize(a) − mainAsk ≤ a(w+G) + (1+log a/2)`——这里 `chowlaSelbergConst` 与 Stirling 项共同作用（对应"消项表"第一行）。
3. **level**：由 `logLevelTarget` 与 `log_N_mem_window` 得 `m(w+G) − (G + 15/2·log b) ≤ log N`——这就是水平 `N` 支付超额（"消项表"第二行）。
4. **calc 合流**：首行恒等式展开 `heightPerRow`；代入 2、3 后 `m·a·(w+G)` 项相消；末行用 `D.le_of_hasLogBound` 收到 `budget`。

**依赖**：`log_stirlingSeq` 系列、`Data.jetSize`/`mainAsk`/`remainder`、`logLevelTarget`、`D.le_of_hasLogBound`。

## 3.3 引理：`exists_rat_log_eq_and_padic_norm_eq`（`ShortAndEnough.lean:21–26`）——构造"除数 q"

**陈述**：对有限素数集 `T` 与在 `T` 外为零的整数族 `g_l`，存在有理数 `q > 0` 使 `log q = ∑_{l∈T} g_l log l`，且在每个素数 `l` 处 `‖q‖_l = ‖l‖_l^{g_l}`。

**证明**：直接取 `q = ∏_{l∈T} l^{g_l}`（允许负指数）；p-adic 赋范因互素性只剩单个因子。

**作用**：在 `short_forms` 中取 `T = nonsplitPrimes ∪ {N}`、`g_l = ⌊allowedLoss_l − 𝟙_{非分裂}·gain_l⌋`，造出"`q` 把收益除掉、再减去允许损失"的有理数——这把"可除性"翻译成一个具体的缩放因子。

## 3.4 引理：`Data.short_forms`（定理 A 本体，`ShortAndEnough.lean:138–168`）

**陈述**（精简）：存在 `q > 0` 与 `B_s = q·projectedPoincare(s)`，使得
- (a) 满足 `‖Θ₁ B_s φ‖²_σ ≤ exp(h_main − m·rem + 𝓑 log b)` 的整分歧列 `φ` 张成分歧列空间；
- (b) 对任意有限 `t ⊆ 𝖦` 与取自 `⋃_{s∈t} B_s(integralRamified)` 的族 `y`，有 `IndexLe y (#t·dim(columns)·𝓑)`。

**证明骨架**：
1. 用 3.3 造 `q`（"divides out the gains, less the allowed losses"）。
2. 取 seesaw 恒等式选出的常数、群与集合 `(Ψ, G, S)`。
3. (a) 由 `normSqAt_goodProjTranslate_le` 与 `weylNormSq_Bmu_le` 控制范数，`grw [heightPerRow_le]` 代入 3.2 的上界，再用 `sum_allowedLoss_mul_log_le` 收口。
4. (b) 由 `exists_indexDvd_Bmu_divisible`、`IndexDvd.sup` 造 index 见证，把整除转成行列式下界（`Valuation.integers.le_of_dvd`、`norm_p_eq_inv`）。

**依赖**：`D.seesaw`、`heightPerRow_le`、`weylNormSq_Bmu_le`、`exists_indexDvd_Bmu_divisible`、`D.span_short_ramifiedColumns` 等。

## 3.5 定理 A 的支撑引理（逐条速览）

| 引理 | 位置 | 作用 |
|---|---|---|
| `Data.span_short_ramifiedColumns` | `Columns/SizeEstimates` | 短列张成分歧列 |
| `Data.weylNormSq_Bmu_le` | 同上 | 提升链在所有共轭处的范数上界 |
| `Data.exists_indexDvd_Bmu_divisible` | 同上 | 提升链的可除性与小指数 |
| `Data.IsGoodDatum.exists_hecke_transfer` | `TwistedHecke/` | Hecke 转移：可除性的机器（related work: Arsovski；Liu–Truong–Xiao–Zhao 等） |
| `Data.normSqAt_goodProjTranslate_le`、`goodProjTranslate_mem_integralForms` | `Columns/` | 投影 Poincaré 的范数界与整性 |
| `sum_allowedLoss_mul_log_le` | `ShortAndEnough` | 允许损失的总预算 |
| `Data.logLevelTarget`、`log_N_mem_window` | `Data/` | 水平 `N` 的选取窗口 |

关于 `exists_hecke_transfer` 一类的引理，代码注释列出大量 related work（Rallis、Lafforgue、Berger、Prasanna、Gross 等）。按项目约定，这些是"已知类似结果/出处"，**不是证明依赖的公理**；每一步仍由 Mathlib 证明。

---

# 第 4 章　定理 B：足够的形式（enough forms）

> 本章对应 `ShortAndEnough.lean`、`New/Filling/`、`New/RealPlace/`、`New/DiscreteSeries/`。

**定理 B 的一句话**：存在少量平移 `s ∈ 𝖦`，使投影 Poincaré 像的张成覆盖目标空间的绝大部分（比例 `1 − 4/b²`）。它回答："定理 A 造出的短形式够不够多，能否张满目标？"

## 4.1 引理：`Data.enough_forms`（定理 B 本体，`ShortAndEnough.lean:173–178`）

**陈述**：

```lean
0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
∃ t, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log(1 + D.b ^ 2) ∧
  (1 - 4 / D.b ^ 2) * D.rowDim ≤ finrank ℂ (⨆ s ∈ t, (D.projectedPoincare s).range)
```

**直觉**：只需 `#t·dim(columns) ≤ 5·dim(rows)·log(1+b²)` 个平移，就能张成至少 `(1−4/b²)·dim(rows)` 维——"少数平移张满"。缺失的 `4/b²` 份额正是后面用 `crude_rows` 补全的部分。

**证明**：列非零来自 `columnCoords.nontrivial`；行非零来自 `finrank_rows_ne_zero`；核心调用 `exists_few_translates`（`Heights/OneDeterminant.lean:97`）配上 `D.ramifiedColumns_fill_rows`，再用 `finrank_mono` 把维数下界转移到 `projectedPoincare` 的像。

## 4.2 引理：`Data.ramifiedColumns_fill_rows` 与 `exists_few_translates`

- **`ramifiedColumns_fill_rows`**（定理 B 的核心，`New/Columns/`）：证明分歧列的平移能填满行空间。related work: Rallis (1982)、V. Lafforgue (2011) 等。
- **`exists_few_translates`**：一个线性代数/群作用引理——若一族子空间在群作用下张成全空间，则存在少量平移已经张成"几乎全部"。它把"填满"量化为 `log(1+b²)` 级别的平移数。

## 4.3 Filling 模块：第二矩与 filling

定理 B 的解析来源在 `New/Filling/`（related work: Friedberg、Jacquet、Blomer–Buttcane、Petersson 等）：

| 引理 | 作用 |
|---|---|
| `Filling.sum_le_of_positive_type` | Poincaré 级数和的第二矩 |
| `Filling.CharsAgree.exists_hasLevel` | 字符一致 ⇒ 存在水平 |
| `Filling.energy_le_of_level_pairs` / `energy_le_of_linkEnergy_le` | crude bound 系列 |
| `Filling.lintegral_classCutoff_eq_unipCovolume` | 幺幂余体积的显式值 |
| `Filling.HasLevel.norm_shared_vector_lt` | block bound：共享向量很短 |
| `Filling.enorm_amplitudeSum_le_classSize` | 振幅和的块估计 |

这些引理合起来构成"`IsSpread`"性质：Poincaré 级数的平移在目标空间中是"铺开"的（spread），从而 `exists_translate_finrank_comap_le` 给出少数平移即可张满。

## 4.4 RealPlace 与 DiscreteSeries

- **`Gauge.formModulus_sq_le_of_heads`**（`RealPlace/LocalTheorem.lean`）：局部定理——用 Bessel 函数与 Kloosterman 型积分控制形式在实位处的模（related work: Muić、Miličić、Wallach、Michel–Ramakrishnan–Yang 等）。
- **`norm_poincare_period_sub_le`**（`DiscreteSeries/`）：离散级数系数与大 Bessel 函数的估计，服务定理 B 与 C 的周期控制（related work: Nelson–Venkatesh、H. He、B. Sun）。

---

# 第 5 章　定理 C：整形式很长（integral forms are long）

> 本章对应 `LongForms.lean`、`New/Selmer/`、`New/Rows/`、`New/Exchange/`、`New/Heights/`。这是下界链，证明的核心图形在这里完成。

**定理 C 的一句话**：若一族 `n ≥ (1−4/b²)·dim(rows)` 个线性无关的行，指数 ≤ δ，且未扭曲提升的平方余体积 ≤ `e^V`，则 `dim(rows)·(h_main − 3L) ≤ V + 2δ`——即"整形式很长"，给出 `h_main` 的下界。

## 5.1 引理：`exists_isFitFamily`（`Selmer/FitTwistsExist.lean:24`）

造一族扭曲 `θ ι`（每个 `ι : ℂ ≃ ℚ̄_ℓ` 一个），满足同余约束 `IsFitFamily`。related work: Ribet 型 Fitting 理想、扭曲降低 Selmer 秩（Dasgupta–Kakde–Silliman–Wang、Bellaïche–Chenevier、Prasanna、Klosin、Mazur–Rubin 等）。它是下界链的起点：为"在每个 p-adic 位分开处理"提供扭曲参数。

## 5.2 引理：`volume_iota_eq_prod_liftVolume`（`Rows/RowVolume.lean`）

链的体积 = 常数 × 各 lift 体积之积：`𝔷(ϑ) = ‖c ϑ‖^D · ∏_j λ_j(ϑ)`。这是把"整条提升链的行列式"分解为"m 个单提升的行列式"的关键分解。

## 5.3 引理：`heightLe_liftVolume_ratio`（`Rows/LiftVolumeHeight.lean:103`）

每个 lift 相对平凡扭曲多赚 `rowDim·k` 的高度：`HeightLe` 估计说，单个提升体积比 `liftVolume(1,j)/liftVolume(θ ι,j)` 的高度 ≤ `k(log b·𝓑₀ − 𝖴)`。related work 极长（C. Wu、Ginzburg–Jiang–Soudry、Jiang–Wu、Bannai–Kobayashi、Poor–Yuen、Khuri-Makdisi、T. Yang、Hida 等）。

## 5.4 两个比率的高度（`LongForms.lean:19–58`）

**`heightLe_volume_ratio_sq`**（2.1）：若 `θ ι` 是 `IsFitFamily`，则族 `𝔷(1)²/𝔷(θ ι)²` 的高度 ≤ `2·rowDim·(2·logB·budget − h_main)`。
证明：用 5.2 分解体积；`m` 个 lift 的高度（每 lift `D(log b·𝓑₀ − 𝖴)`，且 `m·k·𝓑₀ = budget`、`m·k·𝖴 = h_main`）经 `HeightLe.prod` 合并；常数项高度 `2·logB·budget`；最后 `field_simp` 化简系数。

**`heightLe_volume_rows`**（2.2）：族 `𝔷(θ ι)/𝔷(1)` 的高度 ≤ `V + 2δ + rowDim·b`。
证明：取 index 见证与 `crude_rows`（补全基的"较粗形式"）；用 `exists_extend_basis_of_span_eq_top` 把 `y` 补成基；用 `one_determinant`（`Heights/OneDeterminant.lean:129`）配合余体积界 `hV` 估行列式；最后把 `2δ + D·b` 压进 `2δ + D·logB·budget`。

## 5.5 引理：`Data.integral_forms_long`（定理 C 本体，`LongForms.lean:63–71`）

**证明骨架**（这是全证明最漂亮的几行之一）：

1. 取 `exists_isFitFamily` 的扭曲族与体积分解 `Z`。
2. **乘积公式**：`(𝔷θ/𝔷1)² · (𝔷1²/𝔷θ²) = 1`，而常数族 `1` 的高度 ≥ 0（`HeightLe.nonneg`）。于是 5.4 两个高度估计之和 ≥ 0：
   ```
   0 ≤ 2(V + 2δ + rowDim·b) + 2·rowDim·(2·logB·budget − h_main)
   ```
3. `linarith` 配合 `rowDim·b ≤ rowDim·(logB·budget)`（`D.le_of_hasLogBound`）得 `rowDim·(h_main − 3L) ≤ V + 2δ`。

**核心机制**：高度的可加性与乘积公式——把两个"比率"的高度相加，体积项抵消，只剩主量与误差。这是 Gelfond–Schnirelman 型论证在 height 语言中的体现。

## 5.6 引理：`Data.exists_family_covolumeSq_le`（A+B 合流，`LongForms.lean:78–92`）

取 `short_forms` 的 `(q,B,S,index)` 与 `enough_forms` 的 `t`；令 `Y = ⋃_{s∈t} B_s(S)`，用 `exists_fun_fin_finrank_span_eq` 取一组基 `y`。输出：

```
∃ n, ∃ y, LinearIndependent ℂ y ∧
  (1 − 4/b²)·rowDim ≤ n ∧
  (∃ δ ≤ 5·rowDim·log(1+b²)·budget, IndexLe y δ) ∧
  ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp(n·(h_main − m·rem + 𝓑 log b))
```

这正好满足定理 C 的假设，供 `star_inequality` 直接调用。

---

# 第 6 章　主不等式 (⋆)：三条线的合流

> 本章对应 `New/Main.lean:121–145`。

## 6.1 `star_inequality` 的精确陈述与逐行解读

```lean
lemma star_inequality {P} {D : Data P} :
  D.m * D.remainder ≤ D.logB ^ 2 * D.budget
```

即 `m·rem ≤ (log b)²·𝓑`。注释称它为"加权非分裂素数的上界"。

**证明逐段解读**（这是整份证明的收束点，值得逐句看）：

**第一段：设元与粗界。**
```
d := rowDim（>0），  L := logB·budget，
h := mainHeight − m·remainder + L
crude : −h ≤ b²·x⁹⁹
```
`crude` 来自 `abs_mainHeight_add_remainder_le`（4.2 节的粗界）：`|h_main| + m|rem| ≤ b² x⁹⁹`。

**第二段：上界（定理 A+B）与下界（定理 C）拼成夹逼。**
```
d·(mainHeight − 3L) ≤ d·h + (d−n)·(−h) + 2δ        -- 由 integral_forms_long
                    ≤ d·h + 4/b²·d·(b²x⁹⁹) + 2·(5·d·log(1+b²)·budget)
```
第一步是定理 C：`rowDim·(h_main − 3L) ≤ V + 2δ`，代入 `V ≤ n·h`（来自 `exists_family_covolumeSq_le` 的余体积界 `exp(n·h)`，取对数）后整理，其中 `(d−n)·(−h)` 是缺失维度（`n ≥ (1−4/b²)d`）的贡献。第二步用 `crude` 控制缺失维度、`index` 控制 `δ`。

**第三段：消项与收口。**
展开 `h = mainHeight − m·rem + L` 后 `d·h` 里的 `h_main` 与上界端相消；除以 `d > 0` 得
```
m·rem ≤ 4L + 4·x⁹⁹ + 10·log(1+b²)·budget
```
最后一行 `D.le_of_hasLogBound` ——用尺度表自动验证右端 ≤ `(log b)²·budget`。∎

## 6.2 "什么在哪里抵消"表（`New/Main.lean:77–88`，原文）

| 量 | 在何处抵消 |
|---|---|
| `𝖴`（`dirCost`）作为 `h_main` | 上界对下界，`star_inequality` 最后一步 |
| `chowlaSelbergConst` 在周期 `bigOmega`、Stirling 中 | `heightPerRow_le` 的 `excess` 一行 |
| `m(w̄ + G)`，`logLevelTarget` 的主项 | `heightPerRow_le` 第三步（水平 vs m 个 excess） |
| `log x`、`log x₁`、`−1−chowlaSelbergConst` | `remainder_eq` 中素数求和 vs `mainAsk` |

这张表是理解证明"为什么常数都对得上"的钥匙：`chowlaSelbergConst`（Selberg–Chowla 常量）在 CM 周期 `bigOmega` 与 Stirling 展开中以相反符号出现，故消失；水平 `N` 的对数恰被 `m` 个 excess 的主项抵消；素数和的常数项被 `mainAsk` 的均值抵消。剩下的只有误差预算。

## 6.3 素数和线：`remainder_eq` 与粗界

- **`Data.remainder_eq`**（`ShortAndEnough.lean:86–112`）：
  ```
  rem = a·(#thick·(R_{N₀}(x) − R_{N₀}(x₁)) + #tops·R₁(x₁))
  ```
  证明用"当 τ 跑过 tops 时，`−ν τ` 恰好命中每个 thick place（若 `ν ≡ 1 mod N₀`）"的重指标（`Equiv.divRight`），把素数和改写成 `primeError` 组合；模 1 的常数由 `re_logDerivMean_one = −1−chowlaSelbergConst` 给出；主项在差中相消。related work: Davenport, *Multiplicative Number Theory*。
- **`Data.abs_mainHeight_add_remainder_le`**：`|h_main| + m|rem| ≤ b² x⁹⁹`，用 `|λ(ν)| ≤ 2ν` 界住素数求和。

---

# 第 7 章　单侧界：选取第二尺度

> 本章对应 `New/Main.lean:149–167`、`PrimeError.lean`、`OneSidedCriterion.lean:41–100`。

## 7.1 `primeError` 与 `IsPolar`

`primeError d M x = R_M(x)` 是加权非分裂素数之和的余项（`PrimeError.lean:38`）。四个基础定义：`lambdaClass`（权重 `λ(ν)=Λ(ν)(1−(ν/d))`，ν≡1 mod M）、`lambdaSum`、`logDerivMean`、`primeError`。关键引理：

- **`re_logDerivMean_one`**（`:52`）：`Re logDerivMean(1) = −1 − chowlaSelbergConst d`；
- **`primeError_eq_sum`**（`:60`）：把 `R_M(z)` 写成 `∑_{ν≤A} λ(ν)(A/ν − A/z)⁺/A − log z/φ(M) − Re logDerivMean(1)`（Davenport 型有限恒等式）；
- **`isPolar_primeError`**（`:69`）：若 `d ≡ 7 mod 8` 且 `M.Coprime d`，则 `v ↦ R_M(e^v)` 是 **`IsPolar`** 的——其 Laplace 变换在 `Re s > 0` 亚纯、至多一阶极点，留数为
  `∑_ξ (ord L̃(ξ) − ord L̃(ξ(·/d))) / (φ(M) s(1−s))`。
  这是把"素数和"翻译成"L 函数零点"的解析桥梁。

`IsPolar` 的定义（`Lib/Analytic/Landau/PolarLandau.lean`）：函数 `E = O(e^v)`，其变换 `∫₀^∞ E(v)e^{(1−s)v}dv` 在 `Re s > 0` 亚纯、至多单极点、给定留数。

## 7.2 `IsPolar.exists_window_sub_mul_le`：长窗中的好第二尺度

**陈述**（`OneSidedCriterion.lean:73–100`）：若 `E, E'` 都是 `IsPolar`，则对一切充分大的 `t` 与任意 `X ∈ [0, e^t]`，存在 `u ∈ [t, t²]` 使
```
E(u) − X·E'(u) ≤ e^{−t}.
```
**直觉**：这是 Pintz / Kaczorowski 型的"选点"引理——在一个长窗口里总能找到一个点，使两个 polar 函数的线性组合很小。related work 正是 Pintz（π(x)−li(x) 变号）、Kaczorowski（余项变号）。

**证明骨架**：先用矩估计 `IsPolar.eventually_moment_le`（积分号下求导 + Taylor 余项截断，得 `|∫ v^k e^{−3v}E| ≤ k!·t/R^k`）；反设对所有 `u∈[t,t²]` 组合都 `> e^{−t}`，构造一个在 `(0,∞)` 上积分显然 ≥ 0 的函数，再用 `k ≈ t²/9` 的 Laplace 变换逐项估计证明三项各 ≤ 负项的三分之一，从而积分 < 0，矛盾。

## 7.3 `eventually_primeError_le_rpow`：单侧界

**陈述**（`Main.lean:149–167`）：对参数 `P` 与 `0 < ε < 1/100`，
```
∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x^(8ε − 1/2).
```

**证明骨架**：
1. `exists_data P` 取数据 `D`（`log b = x^ε`）。
2. 用 `isPolar_primeError`（模 `N₀` 与模 `1` 两次）得两个 polar 函数；调用 7.2 的窗口引理，选 `u = log x₁ ∈ [t,t²]`（`t = 10⁶ log x`）使
   `R_{N₀}(x) − (#tops/#thick)·R₁(x₁) ≤ x^{−10⁶}`。
3. 把 `D` 的 `logX₁` 改成 `u` 得 `D'`；用 `remainder_eq`、`tops`、`card_placeClass_eq` 解出
   `primeError_{N₀}(x) = D'.m·D'.remainder/(D'.m·D'.a·#thick) + (R_{N₀}(D'.x₁) − (#tops/#thick)R₁(D'.x₁))`。
4. 第一项用 `star_inequality` 界住（`≤ f a log⁵b/(m·a·#thick) ≤ φ(N₀) log⁶ b/√x`，再 `log b = x^ε`）；第二项用窗口引理的 `x^{−10⁶}`。合并得结论。

**这是全证明的"物理内容"所在**：(⋆) 提供 `m·rem` 的上界，窗口引理提供"差分 `R(x)−cR(x₁)` 很小"，两者相加给出单点 `R(x)` 的单侧上界 `x^{−1/2+8ε}`。

---

# 第 8 章　Landau 判别：从单侧界到无零点半平面

> 本章对应 `OneSidedCriterion.lean:28–36`、`Lib/Analytic/Landau/PolarLandau.lean`。

## 8.1 `entireL_ne_zero_of_primeError_le`（Landau 引理式判别）

**陈述**：设 `β > 1/2`，`a : ZMod M` 为单位，且每个素数 `d ≡ a` 都满足 `d ≡ 7 mod 8`、`M.Coprime d`、`∀ᶠ x, primeError d M x ≤ x^{β−1}`。则对任意 `χ mod M`、`ρ` 满足 `β < Re ρ`，有 `entireL χ ρ ≠ 0`（`entireL` 是去掉极点的完备 L 函数）。

**直觉**：若 L 函数在 `Re s > β` 有零点，则 `R_M(x)` 的 Laplace 变换（7.1 的 polar 函数）在该处有极点，留数与零点阶数相关；但单侧上界 `R_M(x) ≤ x^{β−1}` 迫使 Laplace 变换在 `Re s > β−1` 解析，特别在 `ρ` 处无极点——矛盾。

**证明骨架**：
1. `exists_entireL_quadTwist_ne_zero` 取素数 `d,e` 与二次扭曲，使 `entireL(χ·(·/d))` 在 `β+i|ρ.im|` 非零；
2. 由 `isPolar_primeError`（`(h d e).1.elim`）得 polar 函数，用 `IsPolar.landau` 把单侧界转成留数为 0（`β < Re ρ ⇒ r(ρ)=0`）；
3. `tendsto_sub_mul_logDeriv_entireL` 把"留数为 0"转成 `entireL(χ·(·/d)) ρ ≠ 0`；
4. 把二次扭曲的非零传回 `entireL χ ρ ≠ 0`。

related work：Landau（1905）、Montgomery–Vaughan（*MTN I* §15）、M. Suzuki（2024）——"对 `1 mod q` 素数的加权和单侧界 + 无实零点 ⇒ 无零半平面"的经典路线。

## 8.2 为什么这条路线有效

经典 Dirichlet 类数/零点-free 区域证明依赖 `L(1,χ) ≠ 0`；这里的方法不同：它从**素数计数的单侧不等式**直接排除半平面零点。关键在于 polar 函数的留数公式（7.1）把零点阶数编码为留数，而单侧界让 Landau 引理强制留数为零。这就是 "Gelfond–Schnirelman method" 的本质：用素数和的符号/大小信息反推 L 函数的零点分布。

---

# 第 9 章　收尾：GRH、RH 与零点落线

> 本章对应 `New/Main.lean:174–204`。

## 9.1 `New.grh`：核心结论（`Main.lean:174–190`）

**陈述**：`DirichletLNonvanishingRightOfHalf`，即定理 3。

**证明骨架**：
1. 给定 `χ mod q`、`ρ` 满足 `Re ρ > 1/2` 且非极点例外。令
   `ε := (min(ρ.re, 1) − 1/2)/51`，则 `ε > 0`、`ε < 1/100`、`8ε + 1/2 < ρ.re`。
2. 把 `χ` 换级到模 `N₀ = 18480·q` 与剩余类 `N₀/2 − 1 = 9240q − 1`（其平方 mod `N₀` 为 1，是单位）；由 `LFunction_changeLevel` 得 `entireL (χ.changeLevel …) ρ = 0`。
3. 调用 8.1 的 `entireL_ne_zero_of_primeError_le (β := 8ε + 1/2)`：
   - `β > 1/2`：由 `ε>0`；
   - `a = 9240q − 1` 是 `ZMod N₀` 的单位：`(9240q−1)² = 1`；
   - 每个素数 `d ≡ a (mod N₀)` 给出参数 `P`（`N₀,d` 满足 `Parameters`），而所需的单侧界正是第 7 章的 `eventually_primeError_le_rpow P`。
4. 于是 `entireL χ ρ ≠ 0`，与假设零点矛盾。∎

## 9.2 `New.zeros_on_line`：L 函数零点落线（`Main.lean:194–196`）

**陈述**：`DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine`（定理 3 ⇒ 定理 4）。

**证明**：若 `0 < Re s < 1`、`L(s,χ)=0` 且 `Re s ≠ 1/2`，则 `1−s` 落在 `Re > 1/2` 半平面。函数方程 `LFunction_one_sub_eq_zero`（`Lib/General/NumberTheory/ZeroSymmetry.lean:27–33`）说：`L(s,χ)=0 ⇒ γ-因子为零 或 L(1−s, χ⁻¹)=0`；`Complex.Gammaℝ_ne_zero_of_re_pos` 排除 gamma 分支（因为 `0 < Re s < 1`），于是 `L(1−s,χ⁻¹)=0`，与定理 3 矛盾。代码用一行 `grind [...]` 完成。

## 9.3 `New.zeta_zeros_on_line`：ζ 零点落线（`Main.lean:200–204`）

**陈述**：`DirichletLNonvanishingRightOfHalf → RiemannZetaZerosOnLine`（定理 3 ⇒ 定理 1/2）。

**证明**：取模 1（唯一特征，即主特征，`L(·,1)=ζ(·)`）；对 `s` 与 `1−s` 用定理 3，配合 `riemannZeta_zero`（`ζ(0) = −1/2`，排除边界）、`completedRiemannZeta_one_sub`、`Complex.Gammaℝ_eq_zero_iff`（排除 gamma 零点），得 ζ 的非平凡零点都在 `Re s = 1/2`。∎

## 9.4 五个定理如何汇总

`src/Main.lean` 全文只有 13 行有效代码：

```lean
theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh
theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := riemannHypothesis
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh
theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh
theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ LFunction_eq_zero_re N χ
```

五个定理全部由 `New.grh` 一个核心结论（加函数方程）导出——这就是"为什么 `New.grh` 是整份证明的心脏"。

---

# 第 10 章　公理、可信性与文献对应

## 10.1 公理集

本机实测（`#print axioms`，见 `verify_grh.sh`）：五个定理均只依赖

```
[propext, Classical.choice, Quot.sound]
```

| 公理 | 含义 | 为何可接受 |
|---|---|---|
| `propext`（命题外延性） | `P ↔ Q ⇒ P = Q` | Lean 核心逻辑标准公理，符合命题作为真值载体的语义 |
| `Classical.choice`（选择公理） | 从 `∃ x, P x` 非构造地取见证 | 等价于现代数学通行的选择原则；只使定义 `noncomputable` |
| `Quot.sound`（商类型可靠性） | `r a b ⇒ Quot.mk r a = Quot.mk r b` | 有理数、`ZMod N`、完备化等商结构的基础规则 |

这三条是 Lean 4 标准环境中广泛接受的"安全"公理；项目未引入自定义公理，GRH 是被证明的定理而非假设。证明因此**非计算性**（不可提取算法），但**内核可检验**。

## 10.2 可信性边界（必须保留的限定）

- 只依赖上述三公理，无 `sorry`、无额外公理。
- 构建、内核重放、Comparator 比对（README 记载）均已完成；本机复验了公理审计与完整编译。
- `Challenge.lean` 中的 `sorry` 仅用于 Comparator 对照，不被任何文件 import，不参与 `lake build`。
- **但**：项目 README 明确说 "only machine-checked; no mathematician has read the proof; there is no accompanying paper"；Lean 不检查注释与 GUIDE。本文的中文叙述是导读，不是数学审阅的替代品。

## 10.3 文献对应（代码注释指向，非证明依赖）

代码各文件头的 "Related work" 注释把所用思想对应到文献（均非证明依赖的公理）：

| 数学思想 | 代码步骤 | 文献（注释所列） |
|---|---|---|
| Gelfond–Schnirelman 方法 | `(⋆)`、`eventually_primeError_le_rpow` | Pritsker (2005)；Granville–Stark (2000) |
| 有限域曲线计数 | 素数加权计数、Hecke 除子界 | Bombieri (1973)；Weil (1948)；van Frankenhuijsen (2008) |
| Landau 单侧判别 | `entireL_ne_zero_of_primeError_le` | Landau (1905)；Montgomery–Vaughan；M. Suzuki (2024) |
| 窗口选点 | `exists_window_sub_mul_le` | Pintz (1976–78)；Kaczorowski (1984) |
| 素数求和有限恒等式 | `primeError_eq_sum` | Davenport, *MTN* |
| Selberg–Chowla 常量 | `chowlaSelbergConst`、`bigOmega`、抵消表 | Selberg–Chowla；代码常量 `γ − Re L′/L(1,(·/d))` |
| theta lift / seesaw / Siegel–Weil / Rallis | 定理 A、B、C 的余体积与周期 | Kudla (1984)；Gan–Qiu–Takeda (2014)；Rallis；J.-S. Li (1992)；T. Yang (1997)；Weil (1965) |
| Shimura 簇、Galois 表示、p-adic Hodge | `Lib/Shimura`、`Lib/GaloisRep`、`Selmer` 等背景 | Shimura；Edixhoven–van der Geer–Moonen；Kisin 等 |

`REFERENCES.md` 统计 196 条引文：57 条"已比对且位置确认"、7 条"未比对"、30 条"二手确认位置"、102 条"找到作品、无位置"。

## 10.4 两个版本的关系

| 维度 | 可读版 `grh/` | 精简版 `grh-compact/`（本文） |
|---|---|---|
| 行数 | ~300,000 | ~76,000 |
| 文件 | `Lib` 495 + `New` 306 | `Lib` 573 + `New` 219 |
| 主不等式位置 | `New/Reduction/MainInequality.lean` 等 | `New/Main.lean`（一个文件） |
| 结论 | 同样五定理 | 同样五定理（类型逐字相同） |
| 阅读体验 | 为可读性设计 | "写得短，不是写得易读" |

谱系：Alpöge 原证明（alpo.ge/remark.pdf）→ 可读版 → 精简版；方法同一，结论同一，精简版重写了部分步骤。

---

# 附录 A　核心引理总表

按证明链顺序列出本文讲解的引理（行号以当前仓库为准；`S/E/L/O/P/M` 分别是 `ShortAndEnough`、`Endgame`、`LongForms`、`OneSidedCriterion`、`PrimeError`、`Main` 的缩写）。

| # | 引理 | 位置 | 链位置 / 角色 |
|---|---|---|---|
| 1 | `structure Parameters` | `Data/Different.lean:21` | 固定参数 N₀、d |
| 2 | `Data.HasLogBound` / `le_of_hasLogBound` | `Data/Magnitudes.lean` | 尺度指数比较机制 |
| 3 | `exists_data` | `Data/DataExist.lean` | 每个大 x 的 admissible data |
| 4 | `Data.mainHeight` / `mainAsk` / `remainder` | S:32/36/42 | 核心记号 |
| 5 | `heightPerRow_le` | S:48 | 上界：水平 N 支付 excess |
| 6 | `exists_rat_log_eq_and_padic_norm_eq` | S:21 | 定理 A：造除数 q |
| 7 | `short_forms` | S:138 | **定理 A** |
| 8 | `enough_forms` | S:173 | **定理 B** |
| 9 | `heightLe_volume_ratio_sq` | L:19 | 下界：𝔷1²/𝔷θ² 的高度 |
| 10 | `heightLe_volume_rows` | L:39 | 下界：𝔷θ/𝔷1 的高度 |
| 11 | `integral_forms_long` | L:63 | **定理 C** |
| 12 | `exists_family_covolumeSq_le` | L:78 | A+B 合流 |
| 13 | `remainder_eq` | S:86 | 素数和线 |
| 14 | `abs_mainHeight_add_remainder_le` | S:74 | 素数和粗界 |
| 15 | `primeError` / `isPolar_primeError` | P:38/69 | 素数和 → polar |
| 16 | `exists_window_sub_mul_le` | O:73 | 选第二尺度 |
| 17 | `star_inequality` | M:121 | **主不等式 (⋆)** |
| 18 | `eventually_primeError_le_rpow` | M:149 | 单侧界 |
| 19 | `entireL_ne_zero_of_primeError_le` | O:28 | Landau 判别 |
| 20 | `New.grh` | M:174 | **GRH 核心** |
| 21 | `New.zeros_on_line` / `New.zeta_zeros_on_line` | M:194/200 | 函数方程收尾 |
| 22 | 五个定理 | `src/Main.lean` | 最终结论 |

# 附录 B　符号与字母表

摘自 `GUIDE.md`（精简版 §3 与完整版 §2），便于阅读代码注释。

| 字母 | Lean | 含义 |
|---|---|---|
| `N₀, d` | `P.N₀, P.d` | `18480 ∣ N₀`；`d ≡ N₀/2−1 (mod N₀)` 的素数 |
| `q₀,q₁,q₂` | 完整版 `P.q₀, D.q₁, P.q₂` | 模数参数（完整版记号）；`q₀` 即精简版的 `N₀`，是 18480 的倍数，商 `q = N₀/18480` |`
| `E, K` | `D.E`, `P.K` | `K=ℚ(√−d)`，`E=K(ζ_{N₁})` |
| `x, x₁, b` | `D.logX, logX₁, logB` | 三个尺度，`log b ≪ x ≪ x₁ ≪ b` |
| `m` | `D.m` | theta 提升个数 `[√x,2√x]` |
| `r, k` | `D.r, D.k` | rows / columns 的秩，`r+1=k+m` |
| `t` | `D.t` | 秩增长步长 `5r` |
| `f` | `D.f` | `E` 的无限位个数 `φ(N₀)·#tops` |
| `a` | `D.a` | a-位处导数阶，`≈ xb` |
| `g` | `D.gProd` | rows 的水平，两素数之积 |
| `N` | `D.N` | columns 的水平素数，`log N ≈ m log b` |
| `ϑ, θ` | `D.Twist`, family | `U(1)` 的 0 权（反循环）特征、扭曲族 |
| `𝖴` | `D.dirCost` | 一个方向的花费 |
| `h_main, rem, 𝓑` | `mainHeight, remainder, budget` | 主量、余项、误差预算 `f a log³b` |
| `𝔷` | `D.𝔷` | 提升链的体积（行列式） |
| `rowDim` | `finrank ℂ D.rows` | 目标空间维数 |
| `ℓ, γ` | `chowlaSelbergConst`, Euler 常数 | Selberg–Chowla 常量 `γ − Re L′/L(1,(·/d))` |
| `w̄, G` | — | `log nominalWeight` 的均值、`log(g·rd_E/2π)` |
| `R_M(x)` | `primeError d M x` | 加权非分裂素数余项 |
| `tops, thick` | `D.tops, D.thick` | `≡1`、`≡−1 (mod N₀)` 的无限位 |

---

*文档结束。本文所有引理均可在 `grh-lean/grh-compact/src/` 中按给出的文件与行号核对；编译与公理审计的原始记录见同目录 `build_full.log` 与 `verify_grh.sh`。*
