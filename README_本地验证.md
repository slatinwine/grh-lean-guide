# 黎曼猜想 Lean 证明 — 本地验证记录

> 对象：2026-11-20 Anthropic 数学家 Levent Alpöge 与 Claude 合作发布的黎曼猜想 Lean 形式化证明
> 本地验证时间：2026-11-22，工作目录 `C:/Users/Z/WorkBuddy/2026-11-22-11-55-24/riemann`
> 权威来源：MIT 验证页 `https://math.mit.edu/~drew/grh/`、Lean 官方博客 `https://leanprover-community.github.io/blog/posts/riemann-hypothesis/`
> 源码仓库：`https://github.com/leanprover-community/riemann-hypothesis`（约 296MB）

---

## 一、结论先行

1. **本地能跑的验证已全部跑通**：下载产物哈希校验、导出文件解压核验、命题陈述存在性核对、社区验证日志审阅——全部通过，无 `sorryAx`、无非标准公理。
2. **完整证明重放本机跑不动**，这是硬性硬件门槛，不是代码问题：
   - 本机：**40GB 内存 / 8 核 / 286GB 可用磁盘**
   - 官方完整验证：con-leche 峰值 **48GB**、nanoda 峰值 **88GB**、`lake comparator` 约 **100GB**
   - 完整证明导出 `solution.ndjson.zst` **7.7GB**（解压 61.6GB），当前网速约 43KB/s，下载需数十小时。

---

## 二、本地实际执行的验证（均通过）

### 1. 来源核验
- MIT 验证页给出的仓库、文件名、哈希与 Lean 官方声明一致。
- 源码镜像确认：`Deicyde/riemann-hypothesis` 已重定向至官方 `leanprover-community/riemann-hypothesis`。

### 2. SHA256 完整性校验（对照官方 SHA256SUMS）
| 文件 | 结果 |
|---|---|
| `Audit.lean` | ✅ 匹配 `5d54e164…d346` |
| `comparator.json` | ✅ 匹配 `8ea890e6…82ff` |
| `challenge.ndjson.zst` | ✅ 匹配 `c24ef99d…1979ff4` |
| `challenge.ndjson`（解压后） | ✅ 匹配 `bd484ac9…dd6ab2b9`，350,862,311 字节 |

### 3. 命题陈述核对（社区四步验证的第 1、3 步）
- 拉取了核心源码 `Challenge.lean`（本地 `./Challenge.lean`，1,222 字节），即只导入 Mathlib、陈述 5 个待证定理的文件。其中 `by sorry` 是**故意的**——这是交给检查器的 challenge，真正证明在 `Main.lean`。
- 解压 `challenge.ndjson`，共 **6,495,712 条导出声明**。
- `comparator.json` 声明的 5 个待证定理全部在 challenge 中找到，各出现 1 次：
  - `riemannHypothesis`
  - `riemannZeta_eq_zero_re`
  - `LFunction_ne_zero_of_half_lt_re`
  - `LFunction_eq_zero_re`
  - `LFunction_eq_zero_re_of_isPrimitive`
- **关键交叉验证**：本地解压得到的 `challenge.ndjson` 哈希 `bd484ac9…`，与官方 README 公布的 `challenge.export` sha256 `bd484ac9…` **完全一致**——说明本地产物就是官方流程第 1 步（Challenge 导出）的产出。
- `permitted_axioms`：`propext`、`Quot.sound`、`Classical.choice`（三个标准公理）。

### 3b. 源码仓库结构（来自官方 README / verification/NOTES.md）
- **原始源码来源**：`https://alpo.ge/lean.tar.gz.part01` … `part14`，合并后 239,275,554 字节，sha256 `9631b4f0…9f49c7fc`。
- **首提交 `40e56bab` 与原始归档逐字节一致**（CI 有 mirror job 复核），包含 175,187 个文件；之后 3 个 PR 删除 10,724 个文件、编辑 18 个，剩 164,464 个 `.lean` 文件；5 个定理陈述未变。
- `export-targets.txt` 证实导出目标 = 5 个定理 + 3 个标准公理（`propext`、`Quot.sound`、`Classical.choice`）+ 基础 Nat/String/List 定义。
- `lean-toolchain` 固定 `leanprover/lean4:v4.33.1`。
- 完整编译依赖 4.94GB 的预编译缓存（`lake exe cache get` / `lake exe mathlib/cache get`）。
- 两个 Lean 版本：证明用 `v4.33.1` 构建导出，判定用 `v4.36.0`（`lake comparator` 从 4.35 才有）。
- 网络说明：git clone 因透明代理 `schannel: server closed abruptly` 中断（本地已复现）；改用 GitHub API 拉取关键文件。

### 4. 社区验证日志审阅（第 2、4 步）
来自 MIT 官方日志 `verify/audit.log`、`verify/con-leche-compare.log`、`verify/nanoda.log`：

- **命题定义**（`RiemannHypothesis`，drawn from `Mathlib.NumberTheory.LSeries.RiemannZeta`）：
  ```
  ∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n, s = -2 * (↑n + 1)) → s ≠ 1 → s.re = 1 / 2
  ```
  即 ζ 函数所有非平凡零点实部 = 1/2，与黎曼猜想标准表述一致。
- **公理审计**：5 个主定理全部只依赖 `[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。环境共 2,701,132 个常量、2,084,256 个定理。
- **con-leche --compare**：检查 1,468,418 条声明，64 线程耗时 3 分 22 秒，峰值内存 48GB，**退出码 0**。
- **con-leche master**：峰值内存 47.8GB，**退出码 0**。
- **nanoda 独立内核**（Rust 实现）：80 线程耗时 27 分 42 秒，峰值内存 88.9GB，**退出码 0**。

---

## 三、本机跑不动的完整重放（官方流程，供更强机器使用）

本地快捷检查脚本 `verify_local.ps1`。官方完整流程（来自仓库 README，需 100GB 内存 / 70GB 磁盘，数小时）：

```bash
export LEAN_ABORT_ON_PANIC=1
export LAKE_ARTIFACT_CACHE=false
export MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4

# 1. 导出 challenge（干净 clone，Lean v4.33.1）
cd "$CLEAN"
lake exe mathlib/cache get
lake build Challenge
lake env lean4export Challenge -- $(cat export-targets.txt) > challenge.export

# 2-3. 沙箱内构建 Main 并导出 solution（无网络）

# 4. 判定（Lean v4.36.0）
lake comparator --config "$CLEAN/comparator.json" \
  --challenge-from-export "$CLEAN/challenge.export" --solution-from-export solution.export
```

镜像快速检查（约 50GB 内存，MIT 验证页推荐的最快独立检查）：
```bash
git clone https://github.com/leanprover/con-leche && cd con-leche
git checkout compare && lake build con-leche
.lake/build/bin/con-leche --compare challenge.ndjson solution.ndjson
```

---

## 四、最终校验汇总

对本地已下载的 8 个文件逐一对照官方 `SHA256SUMS`：

| 文件 | 校验 |
|---|---|
| `Audit.lean` | ✅ |
| `audit.log` | ✅ |
| `challenge.ndjson.zst` | ✅ |
| `challenge.ndjson`（解压后） | ✅ |
| `comparator.json` | ✅ |
| `con-leche-compare.log` | ✅ |
| `con-leche-master.log` | ✅ |
| `nanoda.log` | ✅ |

**结果：8 通过 / 0 失败。**

本地交付物清单（工作目录 `riemann/`）：
- `Challenge.lean` — 核心命题陈述源码（只导入 Mathlib）
- `repo_docs/` — README、NOTES.md、CACHE.md、lakefile、lean-toolchain、comparator.json、export-targets.txt 等关键文档
- `verify/` — MIT 官方验证产物（challenge 导出 + 全部日志 + SHA256SUMS）
- `verify_local.ps1` — 本地快捷验证脚本
- `README_本地验证.md` — 本报告

## 六、完整源码拉取（已完成）

git clone 被代理掐断、单一 zip 限速后，改用**原始来源 `alpo.ge` 的 14 个分卷并行下载**成功：

- `parts/lean.tar.gz.part01` … `part14`（13×18MB + 1×5.1MB）
- 合并为 `lean.tar.gz`：**239,275,554 字节**，sha256 `9631b4f0…9f49c7fc` —— 与官方 NOTES 公布的归档哈希**完全一致**。
- 解压到 `source/lean/`：**175,190 个条目，175,187 个 `.lean` 文件**，与官方模块数一致。此即原始提交 `40e56bab` 的源码（逐字节相同）。
- 关键文件核对：
  - `lean-toolchain` = `leanprover/lean4:v4.33.1`
  - `src/Main.lean`（真实证明入口）五个主定理由证明项给出，非 sorry：
    ```
    theorem riemannHypothesis : RiemannHypothesis := rhOfAll
    theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := rhOfAll
    theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := allChi
    theorem LFunction_eq_zero_re : DirichletLZerosOnLine := claimAll.2.1
    theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine := critAll
    ```
  - `src/Statements.lean`：四个 Prop 定义 + 五个陈述，与 challenge 版完全一致。

> 完整源码已全部落地于 `source/lean/`。此前 git/zip 失败仅因本机代理对这两种方式限速或中断，与源码本身无关。

## 五、分部编译验证可行性（2026-11-22 追加）

**问题：源码能否分部编译验证？结论：能，但本机卡在工具链获取这一步。**

### 构建天然分部
`lakefile.toml` 把 175,187 个模块切为 11 个 `lean_lib`，依赖从底层往上：
`BuildAid → CompanionTheory → Development → Formalism → GroundTheory → GroundTheoryFields → Lemmata → PositivityTheory → ReciprocityTheory → Supplements → Main`。
每个 `.lean` 是独立编译单元（`.lean → .olean →` 内核检查），所以"逐库编译"是官方结构，不是 hack。

### 三种"分部"的区别
| 路径 | 做法 | 本机可行性 |
|---|---|---|
| A 源码逐库编译 | `lake build` 单库，每模块过内核 | 理论可行；需 Lean 4.33.1 + Mathlib |
| B 缓存恢复 | `lake exe cache get` 下 28.6GB `.olean` | 可检查，但信任他人编译结果 |
| C 完整证明验证 | comparator / con-leche 查 61.6GB 导出 | 不可行（40GB < 48–100GB） |

### 本机实测：卡在工具链下载
- `releases.lean-lang.org` 的 302 实际指向 GitHub release，**两个源是同一个**，换源无效。
- Lean 4.33.1 Windows 二进制 583,557,483 字节。16 路 Range 并发曾下到 98.8%，但尾部两段反复被截断；`-C -` 续传对签名 URL 无效；64 路并发全部失败；后期 GitHub release-assets 几乎完全停滞（10 分钟 <1MB）。
- 结论：**当前网络无法可靠获取 583MB 工具链**，这是分部编译的唯一硬阻塞；源码本身已 100% 落地并校验。

### 一键复现脚本
`build_minimal.py` 封装了完整最小闭环，待网络恢复后运行：
```bash
python build_minimal.py toolchain   # 8 路并发下载 + zstd 校验（自适应重试）
python build_minimal.py install     # 安装到 elan，设为默认
python build_minimal.py compile     # 取 Mathlib → 逐库编译 → 编译 Statements.lean
python build_minimal.py status      # 查看进度
```
闭环目标：编译 `Statements.lean`（只 import Mathlib）验证五个命题陈述 + 逐库编译底层库。不做完整证明重放。

## 六、边界说明

- 机器验证通过 ≠ 克雷数学研究所正式认证。千禧年大奖要求正式发表 + 至少两年公开检验。
- 广义部分仅覆盖 Dirichlet L 函数，不含 Dedekind/Hecke/自守 L 函数。
- 证明约 1700 万行、25 万页文字版，人类可读的简化仍是开放工作。
