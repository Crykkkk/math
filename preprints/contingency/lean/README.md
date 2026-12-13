# RectangleBath 的 Lean 验证范围

2026-12-12。Lean 4.26.0，mathlib 提交 `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`。运行 `./check.sh` 可构建并审计全部本地证明模块。首次在新环境运行需要 elan、git、网络和 mathlib 编译缓存。版本及依赖固定在本目录的 lean-toolchain、lakefile.toml 与 lake-manifest.json。本地重建结果见 [verified.txt](verified.txt)。

## 最重要的两个入口

**二行的整数熵分解已经闭合。** [RectangleBath.two_rows](RectangleBath/Boundary.lean#L80) 对任意非空的整数二行表空间，任意列和、第一行总和、列数至少二、任意非负函数，证明

$$
\operatorname{Ent}(f)\le
\sum_{p}\left[\operatorname{Ent}(f)-\operatorname{Ent}(\mathbb E[f\mid p\text{ 外部}])\right].
$$

状态是第一行向量，每格的上界恰为相应列和，第二行逐格取补。条件 `Nonempty` 为边际可行性。`Two.Pair` 只取严格递增的列对。条件期望使用有限集上的实际均匀平均。结论涵盖零列、零行和取零的函数。没有输入耦合、连通性、谱隙或熵不等式。

**三行是一个带明确局部假设的定理。** [RectangleBath.Three.entropy](RectangleBath/Local.lean#L76) 对具体三行表和每个矩形的均匀重抽证明

$$
(a/6)\operatorname{Ent}(f)\le
\sum_{i=1}^3\sum_p [\operatorname{Ent}(f)-\operatorname{Ent}(P_{i,p} f)] .
$$

这里 $i$ 是不动的那一行。除边际可行、列数至少二、非负性和 $0<a\le1$ 外，尚需 [Three.Local](RectangleBath/Local.lean#L40)。其内容是固定行移动一个单位时，另外两行的乘积平均 $A,B$ 允许先交换两个端点再满足 [Cert](RectangleBath/Channel.lean) 中的一个局部比较。允许直接给出 $|\log A-\log B|\le3L/2$，或在 $L\le2$ 时给一个权重 $t\ge aA$ 及两个加权比较式。论文引理 5.4 的证明中取 $a=e^{-8}/(1+4e^6)$，$t$ 是只移动一行的事件上的加权质量。**从任意边际构造该耦合并证明它满足 Local 的全部过程尚未形式化。** 这里没有假设任何全局熵分解或混合结论。

## 证明是怎样接起来的

| 模块 | 已核验的部分 |
|---|---|
| [Entropy](RectangleBath/Entropy.lean)、[Fibers](RectangleBath/Fibers.lean) | 有限均匀律、投影、相对熵比较及归一化指数迭代。每次迭代使目标泛函不减，同时控制投影对数的振幅。 |
| [Coalescence](RectangleBath/Coalescence.lean)、[Intervals](RectangleBath/Intervals.lean)、[TwoRows](RectangleBath/TwoRows.lean) | 每条边有一个投影合并端点，其余投影非扩张。把两个整数区间细分到共同的 $nm$ 个等概率原子，证明边际、邻接性及具体表上的路径和纤维。 |
| [Boundary](RectangleBath/Boundary.lean) | 齐次化和 $t\log t$ 在零点的连续性，补足所有非负函数。 |
| [Channel](RectangleBath/Channel.lean)、[Quantile](RectangleBath/Quantile.lean) | 加权比较转为对数收缩。此外独立证明尾和估计、高端点质量给出的跳跃下界、坏层注入后的求和。这些引理仍需各自的几何前提。 |
| [ThreeRows](RectangleBath/ThreeRows.lean)、[Slices](RectangleBath/Slices.lean) | 三个整行条件期望的熵估计，及从固定一行的二行条件空间转到矩形损失。 |
| [ThreeTables](RectangleBath/ThreeTables.lean)、[Local](RectangleBath/Local.lean) | 完成任意允许的单行，建立每个条件空间的双射，证明单位转移的局部比较可沿路径复合。 |
| [Spectral](RectangleBath/Spectral.lean) | 从给定的平方型不等式到三列估计，从给定的三元组局部估计和重叠计数到全局平方型与特征值不等式。 |
| [Compression](RectangleBath/Compression.lean) | 给定压缩、稠密块等估计后的常数吸收、编码与质量分散的若干代数步骤、附录 A 的通量消去。 |

正文用加微量全局刷新的极值法。Lean 给出另一条推导。设 $V(f)=\sum_i\log P_i f$，令 $Tf$ 正比于 $\exp(V(f)/q)$。相对熵非负使 $\sum_i H(P_i f)-qH(f)$ 在 $T$ 下不减。二行时对任意 $q>b-1$ 振幅比至多 $(b-1)/q$，再去掉松弛。三行时局部估计给出 $2-a/3$，取 $q=3-a/6$，振幅比至多 $(3-a/3)/q<1$。指数迭代没有对零坐标求导。

## 审计边界

[Audit.lean](Audit.lean) 遍历 14 个证明模块内的定理声明，包括私有及编译器生成的声明，拒绝本地显式公理和传递依赖中超出 `propext`、`Quot.sound`、`Classical.choice` 的公理。此次为 245 个声明。这个数字包括自动生成的辅助项。根文件只导入模块和展示公理依赖。通过审计仅说明所述 Lean 命题和假设下的证明通过了检查。

**未覆盖** 一般维数的完整谱隙证明、两轮预热与混合时间推论、连续极限、一般维数的尖锐高熵界，以及附录 B 的整数矩阵计算。附录 B 的脚本和输出位于上级 scripts 目录。Lean 工程没有把这些 Python 输出当作公理。
