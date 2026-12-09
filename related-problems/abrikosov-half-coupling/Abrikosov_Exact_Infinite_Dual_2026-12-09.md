# 双带半耦合的精确无限对偶证书

**研究对象：** Ma Yicen 原稿中的双带最低 Landau 能级模型，耦合 \(\alpha=1/2\)，总平均质量为 \(2\)。

**日期：** 2026 年 12 月 9 日。

**结论：** 本文给出一份解析论证与有向区间计算结合的证明，得到

\[
\boxed{D_*(1/2)=D_{\rm st}(1/2)=D_{\rm sq}(1/2).}
\]

原有 \(8.95\times10^{-136}\) 是旧有限证书的严格缺口上界。本证明构造另一份精确满足 Fourier 约束、全部无限接触条件和全半轴非负性的证书，因此最终缺口等于零。这里没有把非零误差四舍五入成零，也没有用越来越高的磁周期或多项式次数推出等号。

本文的数值部分属于**计算机辅助证明**：精确有理数、整数残差和 MPFI 有向区间验证用于证明明确的不等式；函数本身由精确线性方程及收敛级数定义。全部程序门槛与复现记录见 `EXACT_CERTIFICATE_VERIFICATION.json`。解析换序、Poisson 校准和物理对偶恒等式列在正文，并经随附的独立审查文档交叉核查。这不是由形式化定理证明器内核生成的证明。

## 1. 定理与适用范围

设 \(u_1,u_2\) 为同一常磁场 \(2\pi\) 下的 LLL 场，记 \(\rho_i=|u_i|^2\)，并归一化为

\[
\langle\rho_1+\rho_2\rangle=2,
\qquad
Q_{1/2}(u_1,u_2)=
\left\langle\frac{\rho_1^2+\rho_2^2}{2}
                         +\frac12\rho_1\rho_2\right\rangle.
\]

对任意正整数磁通、任意平坦共同胞形状、任意共同 holonomy，以及该胞上任意两组复 LLL 振幅，均有

\[
\boxed{Q_{1/2}(u_1,u_2)\ge D_{\rm sq}(1/2).}
\tag{1.1}
\]

原稿的 prescribed-flux periodization 定理随后把同一结论传递到无限平面的平稳 LLL 双场分布：只要求归一化平均质量与有限四阶矩。该传递没有二维 Bloch 支撑或相干项的限制。

其中

\[
\begin{aligned}
b_\square&=\sum_{(m,n)\in\mathbb Z^2}e^{-\pi(m^2+n^2)},\\
J_\square&=\sum_{(m,n)\in\mathbb Z^2}(-1)^{m+n}e^{-\pi(m^2+n^2)},\\
D_{\rm sq}(1/2)&=b_\square+\tfrac12J_\square
\approx1.5976540198531328191860528.
\end{aligned}
\tag{1.2}
\]

等质量、相差半对角平移的原胞正方双态达到这个值。于是任意磁通下的下界和该试探态的上界相合，得到所述精确等式。

## 2. 为什么三个非负函数足以处理任意二维相干态

采用二维 Fourier 约定

\[
\widehat f(\xi)=\int_{\mathbb R^2}f(x)e^{-2\pi i x\cdot\xi}\,dx,
\quad g(x)=e^{-\pi|x|^2},\quad s=|x|^2.
\]

需要构造实径向 Schwartz 函数 \(A,B,R\)，以及一个有限非负矩通道

\[
C(x)=g(x)\sum_n\mu_nL_n(2\pi|x|^2),\qquad \mu_n\ge0,
\tag{2.1}
\]

使得

\[
\begin{cases}
A+B+\widehat A+\widehat B=4g,\\[2mm]
\dfrac{A-B}{2}+\widehat R+C=\dfrac12g,\\[2mm]
A,B,R\ge0,\qquad A(0)=D_{\rm sq}(1/2).
\end{cases}
\tag{2.2}
\]

这里保留原来的度数 123 正证书中的 \(\mu_n\)。它们全部非负，非零阶数全属 \(2,3\pmod4\)，且

\[
\mu_2=\mu_3=\frac1{1000}.
\tag{2.3}
\]

为说明 (2.2) 的作用，在任意磁胞上令 \(a_i(q)\) 为磁平移期望值，定义

\[
X_q=\frac{|a_1(q)|^2+|a_2(q)|^2}{2},\qquad
Y_q=\operatorname{Re}\big(a_1(q)\overline{a_2(q)}\big),
\qquad Z=\mathscr F_{\rm symp}Y.
\]

磁平移矩阵基恒等式给出

\[
X\pm Y\ge0,\qquad Z\ge0,\qquad
\mathscr F_{\rm symp}X=X.
\tag{2.4}
\]

中心化全纯乘积的 Taylor 系数给出

\[
M_n=\sum_q g(q)L_n(2\pi|q|^2)Y_q\ge0.
\tag{2.5}
\]

这里没有把不同总动量的系数当作独立变量，也没有丢弃相干相位。它们来自同一对完整物理振幅。

对任意径向 Schwartz 函数，磁胞上的 coset Poisson 恒等式允许把函数 Fourier 变换转移到数组的有限辛 Fourier 变换。令

\[
S=g-\frac{A+B}{2}.
\]

(2.2) 第一式意味着 \(\widehat S=-S\)，故 \(\sum_qS(q)X_q=0\)。第二式随后给出**精确恒等式**

\[
\boxed{
Q_{1/2}
=\frac12\sum_qA(q)(X_q+Y_q)
 +\frac12\sum_qB(q)(X_q-Y_q)
 +\sum_qR(q)Z_q+\sum_n\mu_nM_n.
}
\tag{2.6}
\]

在零模，\((X_0+Y_0)/2=1\)。所有右端项均非负，因而

\[
Q_{1/2}\ge A(0)+\sum_n\mu_nM_n
\ge D_{\rm sq}(1/2)+\frac{M_2+M_3}{1000}.
\tag{2.7}
\]

因此构造 (2.2) 就同时控制了所有允许的二维相干项。新函数不需要满足旧有限 Laguerre 残差范数；直接使用径向 Schwartz 版本的 Poisson 恒等式即可。

## 3. 精确满足 Fourier 约束的参数化

写 \(\mathbf F=(A,B,R)^T\)，设

\[
\mathsf J=
\begin{pmatrix}
-1/2&-1/2&-1\\
-1/2&-1/2&1\\
-1/2&1/2&0
\end{pmatrix},
\qquad
\mathbf F_0=
\begin{pmatrix}\frac32g-C\\\frac12g+C\\0\end{pmatrix}.
\tag{3.1}
\]

精确有理矩阵恒等式 \(\mathsf J^2=I\)，以及径向函数上的 \(\mathcal F^2=I\)，说明

\[
\mathbf F=\mathbf F_0+\mathbf U+\mathsf J\widehat{\mathbf U}
\tag{3.2}
\]

自动满足 (2.2) 的两条线性 Fourier 等式。反过来，所有实径向 Schwartz 解都能这样参数化。

### 3.1 先投影原来的正种子

令 \(\mathbf F^{\rm old}=g(P_+,P_-,P_R)^T\)，取自不变的文件 `half_coupling_local_floor.json`。它由 186 行非负因子及矩权组成，度数仍为 123。其 Fourier 残差并非零，严格上界为

\[
E_{\rm old}<1.19\times10^{-175}.
\tag{3.3}
\]

定义精确仿射投影

\[
\mathbf F^{\rm ex}
=\mathbf F_0+\frac12(I+\mathsf J\mathcal F)
                     (\mathbf F^{\rm old}-\mathbf F_0).
\tag{3.4}
\]

它保持原来的 \(C\)，并使两条 Fourier 约束**精确成立**。没有把原有有理根换成 \(\pi\) 的倍数。

设 \(\mathbf E=\mathbf F^{\rm ex}-\mathbf F^{\rm old}\)。Laguerre 生成式在 \(|z|=1/5\) 上的 Cauchy 估计给出

\[
\left|\partial_s^r\!left[e^{\pi s/3}E_j(s)\right]\right|
\le\frac{5E_{\rm old}}{16}\,6^r e^{-\pi s/3},
\quad r=0,1,2.
\tag{3.5}
\]

投影引入的全部无限归一化接触数据的 \(\ell^1\) 范数小于 \(79E_{\rm old}\)。这项虽小，仍明确计入后续修正预算。

## 4. 一套覆盖全部正方壳层的固定无限原子

取 \(h=1/3\)，定义

\[
\Pi_j(s)=\prod_{a\in I_j}4\sin^2\frac{\pi(s-a)}{p_j}.
\tag{4.1}
\]

| 通道 | 周期 \(p_j\) | 周期内零点集合 \(I_j\) | 谱半径 \(T_j\) |
|---|---:|---|---:|
| A | 72 | \(0,2,4,8,10,16,18,20,26,28,32,34,36,40,44,50,52,56,58,64,68\) | \(7/12\) |
| B | 36 | \(1,5,9,13,17,25,29\) | \(7/18\) |
| R | 18 | \(1/2,5/2,9/2,13/2,17/2,25/2,29/2\) | \(7/9\) |

令 \(\mathcal N_j=(I_j+p_j\mathbb Z)\cap(0,\infty)\)。模 8、模 9 的平方剩余计算证明：它们包含全部需要的三类正方接触半径平方，分别对应

\[
E=\{(m,n)\in\mathbb Z^2:m+n\text{ 偶}\},\quad
O=\{(m,n)\in\mathbb Z^2:m+n\text{ 奇}\},\quad
H=(1/2,1/2)+\mathbb Z^2.
\tag{4.2}
\]

\(A\) 的原点不属于插值条件。其正确值将在第 8 节由 Poisson 恒等式推出。

对 \(n\in\mathcal N_j\) 使用两个可去极点原子

\[
a_{j,n}^{(2)}(s)=e^{-\pi hs}\frac{\Pi_j(s)}{(s-n)^2},
\qquad
a_{j,n}^{(1)}(s)=e^{-\pi hs}\frac{\Pi_j(s)}{s-n}.
\tag{4.3}
\]

令

\[
\Pi_j(n+z)=Q_{j,n}z^2(1+D_{j,n}z+O(z^2)).
\]

固定的纯有理三角估计证明

\[
Q_{j,n}>\frac18,\qquad |D_{j,n}|<\frac54,
\tag{4.4}
\]

以及在整个实轴上

\[
\Pi_A(s)\ge\frac1{16}\operatorname{dist}(s,\{\Pi_A=0\})^2,
\quad
\Pi_B(s)\ge\frac1{9}\operatorname{dist}(s,\{\Pi_B=0\})^2,
\quad
\Pi_R(s)\ge\frac4{9}\operatorname{dist}(s,\{\Pi_R=0\})^2.
\tag{4.5}
\]

两个归一化接触泛函为

\[
\frac{e^{\pi hn}f_j(n)}{Q_{j,n}},\qquad
\frac{e^{\pi hn}[f_j'(n)+(\pi h-D_{j,n})f_j(n)]}{Q_{j,n}}.
\tag{4.6}
\]

它们在同节点的原子系数 \((c_{j,n},d_{j,n})\) 上正好给出 \((c_{j,n},d_{j,n})\)；其他节点的直接贡献都是零。因此对 \(\mathcal T\mathbf U=\mathbf U+\mathsf J\widehat{\mathbf U}\)，全部接触条件成为

\[
(I+K)c=b.
\tag{4.7}
\]

### 4.1 这里的无限级数确实是 Schwartz 函数

每个归一化原子 \(e^{\pi hs}a_{j,n}^{(r)}(s)\) 都有支撑在 \([-T_j,T_j]\) 的紧谱测度。两个原子的测度总变差分别由

\[
V_A<151,\qquad V_B<18,\qquad V_R<36
\tag{4.8}
\]

统一控制，界与节点 \(n\) 无关。于是任意 \(\ell^1\) 系数族给出

\[
U_j(x)=\int_{-T_j}^{T_j}e^{-\pi(h-it)|x|^2}\,d\nu_j(t).
\tag{4.9}
\]

所有空间导数都是有界参数 Gaussian 乘多项式。由于 \(h>0\) 和测度总变差有限，原子级数在每一个 Schwartz 半范数中绝对收敛。Fourier 变换、求导及 Poisson 求和均可合法交换。

二维 Gaussian Fourier 因子为

\[
\widehat{e^{-\pi(h-it)|x|^2}}(\xi)
=\frac1{h-it}\exp\!\left[-\frac{\pi|\xi|^2}{h-it}\right].
\tag{4.10}
\]

归一化后的最慢衰减率满足

\[
\pi\left(\frac{h}{h^2+T_R^2}-h\right)
=\eta:=\frac{23\pi}{174}>0.
\tag{4.11}
\]

## 5. 无限线性系统的存在性已闭合

固定 \(0<n<64\) 为核心 \(F\)，其余为尾部 \(T\)。三通道核心节点数为 \((18,13,26)\)，共 57 个节点、114 个实接触条件。

以下是本轮严格验证的界：

| 对象 | 严格上界 | 证明方式 |
|---|---:|---|
| \(\|(I+K_{FF})^{-1}\|_1\) | \(23.2583044212214949<24\) | MPFI 矩阵区间、整数预条件残差 |
| \(\|K_{FT}\|_1\) | \(40\) | 全部无限源列归约为 35 个相位剩余类，区间上积分 |
| \(\|K_{T,*}\|_1\) | \(3\times10^{-11}\) | 紧谱边缘估计、几何尾、精确有理预算 |

第一行不使用浮点条件数作为证明。实际整数残差满足

\[
\|I-R_0(I+K_{FF})\|_1<1.2443\times10^{-12}.
\tag{5.1}
\]

令 \(S=I+K_{FF}\)。消去核心后，尾部方程是

\[
\big[I+K_{TT}-K_{TF}S^{-1}K_{FT}\big]c_T
=b_T-K_{TF}S^{-1}b_F.
\tag{5.2}
\]

其扰动算子满足

\[
\|K_{TT}-K_{TF}S^{-1}K_{FT}\|_1
< (1+24\cdot40)\,3\times10^{-11}
=2.883\times10^{-8}<1.
\tag{5.3}
\]

所以 (5.2) 的 Neumann 级数在 \(\ell^1\) 中收敛，随后由

\[
c_F=S^{-1}(b_F-K_{FT}c_T)
\]

得到唯一完整解。这是对所有无限节点的一次存在性证明，尾部没有等待继续检查的节点。

## 6. 最终候选：旧正种子、精确接触修正与一个固定齐次方向

对 \(\mathbf F^{\rm ex}\)，用 (4.7) 精确消去它在所有 \(\mathcal N_j\) 上的零阶和一阶接触数据。所得齐次 Fourier 修正记作 \(\boldsymbol\delta\)。

另取固定基线

\[
\kappa=(3/2,1,1/2),\qquad
U_j^{\kappa}(s)=\kappa_j e^{-\pi s/3}\Pi_j(s),
\]

再用同一个无限系统消去 \(\mathcal T\mathbf U^\kappa\) 的全部接触数据，得到齐次方向 \(\mathbf H\)。

**最终函数明确取为**

\[
\boxed{\mathbf F=\mathbf F^{\rm ex}+\boldsymbol\delta+10^{-10}\mathbf H.}
\tag{6.1}
\]

这一定义没有未指定的参数。两个无限系数族都由已证可逆的同一个精确算子唯一确定。

### 6.1 旧种子修正的大小

严格 MPFI 接触求值及整数预条件残差给出

\[
\|b_F^{\rm old}\|_1<6.948\times10^{-17},\qquad
\|c_{F,\delta}^{(0)}\|_1<7.047673\times10^{-17}.
\]

整个无限尾部的旧种子接触数据满足

\[
\|b_T^{\rm old}\|_1<4.735801\times10^{-40}<10^{-35}.
\tag{6.2}
\]

这个估计使用固定区间 \(64\le n<160\) 的严格包络和 \(s\ge160\) 的解析几何尾；后者直接覆盖无穷远。

将投影误差 (3.5) 和无限 Schur 反馈一并计入，完整修正的三通道系数范数满足

\[
\boxed{N_{A,\delta}<7.1\times10^{-17},\quad
N_{B,\delta}<3\times10^{-19},\quad
N_{R,\delta}<1.3\times10^{-19}.}
\tag{6.3}
\]

总范数小于 \(10^{-16}\)，尾系数总范数小于 \(2.2\times10^{-27}\)。

### 6.2 齐次方向的完整系数与大半径正性

有限核心的齐次解满足 \(\|c_{F,H}^{(0)}\|_1<11.15\)，其实际认证上界是 \(11.1443645081295436\)。有限核心中心与真解的差小于 \(1.50857\times10^{-11}\)。完整无限解相对该中心的系数差小于 \(6.01\times10^{-7}\)。

完整三通道范数均小于 \((8.7,2.3,0.4)\)，且所需子集范数均通过精确有理检验。利用最慢谱边缘的精细估计，在所有 \(s\ge32\)，包括每个双零点的可去极限，得到

\[
\boxed{\frac{e^{\pi s/3}H_j(s)}{\Pi_j(s)}\ge\frac{86}{375}>0.}
\tag{6.4}
\]

齐次方向本身在小半径可以为负；这正是保留旧正种子的原因。

## 7. 全半轴非负性的完整闭合

以下所有导数都针对归一化函数

\[
G_j(s)=e^{\pi s/3}F_j(s).
\]

正 Gaussian 因子不改变符号。对任一正接触点 \(m\)，定义删除零阶、一阶项后的商

\[
\mathcal T_m f(s)=
\frac{f(s)-f(m)-(s-m)f'(m)}{(s-m)^2}.
\tag{7.1}
\]

在 \(s=m\) 处按 \(f''(m)/2\) 连续延拓。完整最终函数具有精确双接触，因此

\[
G_j(s)=(s-m)^2\mathcal T_mG_j(s).
\tag{7.2}
\]

### 7.1 齐次方向的有限连续区间

直接对 (7.1) 作稳定展开，避免在零点附近把一个固定绝对误差除以 \((s-m)^2\)。MPFI 对 1244 个闭区间整体求值，且加入统一的 \(10^{-12}\) 解析求积与 Taylor 余项。

计入全部无限系数纠正后，得到

| 通道 | 连续区间 | 完整 \(\mathcal T_m(e^{\pi s/3}H_j)\) 的严格下界 |
|---|---|---:|
| A | \([10,32]\) | \(599/6000\) |
| B | \([7,32]\) | \(999/100000\) |
| R | \([3/2,32]\) | \(999/10000\) |

这里 \(m\) 按最近正节点选择；起点的并列情形向右选根。R 通道末端的根可以是 \(32.5\)，相关 Taylor 线段仍处在已证扰动半轴中，并小于 \(33\)。

结合 (4.5) 与 (6.4)，在各自整个上半轴上可以统一使用较宽松的下界

\[
\mathcal T_m(e^{\pi s/3}H_A)\ge\frac{43}{3000}\quad(s\ge10),
\]
\[
\mathcal T_m(e^{\pi s/3}H_B)\ge\frac9{1000}\quad(s\ge7),
\qquad
\mathcal T_m(e^{\pi s/3}H_R)\ge\frac9{100}\quad(s\ge3/2).
\tag{7.3}
\]

### 7.2 原有有理近似根的处理

没有把近似根当成真根。对旧种子的共同根，MPFI 证明其半径平方 \(\rho\) 与对应真节点 \(m\) 满足

\[
|\rho-m|<10^{-90}.
\]

写旧归一化种子为 \(G_j^{\rm old}(s)=(s-\rho)^2Q(s)\)，则 \(Q(s)\ge0\)。在 \([0,34]\) 上，用原始非负因子得到保守但充分的界

\[
|Q'|<10^{48},\qquad |Q''|<10^{49}.
\]

令 \(a=m-\rho\)，精确恒等式

\[
\mathcal T_mG_j^{\rm old}(s)
=Q(s)+2a\frac{Q(s)-Q(m)}{s-m}+a^2\mathcal T_mQ(s)
\]

从而给出

\[
\mathcal T_mG_j^{\rm old}(s)>-10^{-40}.
\tag{7.4}
\]

对于其他节点，严格连续区间加解析尾证明

\[
|(G_A^{\rm old})''|<10^{-12}\ (s\ge24),\quad
|(G_B^{\rm old})''|<10^{-12}\ (s\ge30),\quad
|(G_R^{\rm old})''|<10^{-12}\ (s\ge12).
\tag{7.5}
\]

最近节点的几何分区恰好与这些区间相容：首个非共同根的 Voronoi 区间左端分别为 A 的 \(27\)、B 的 \(33\)、R 的 \(28.5\)。特别地，B 在 \([30,33]\) 仍使用共同根 \(29\) 的 (7.4)，不错误地把从 29 开始的 Taylor 线段放入 \(s\ge30\) 的曲率估计。

因此三个上半轴统一有

\[
\mathcal T_mG_j^{\rm old}>-\frac1{2\cdot10^{12}}.
\tag{7.6}
\]

### 7.3 最终上半轴的严格正余量

由 (6.3) 的紧谱测度界，投影与接触修正对删除商的总影响分别小于

\[
10^{-13},\qquad10^{-13},\qquad10^{-12}.
\tag{7.7}
\]

将 (7.3)、(7.6)、(7.7) 代入固定 \(\varepsilon=10^{-10}\)，精确有理预算给出

\[
\boxed{
\begin{aligned}
\mathcal T_mG_A&>\frac1{1200000000000} &&(s\ge10),\\
\mathcal T_mG_B&>\frac3{10000000000000} &&(s\ge7),\\
\mathcal T_mG_R&>\frac3{400000000000} &&(s\ge3/2).
\end{aligned}}
\tag{7.8}
\]

所以最终三个通道在各自上半轴上非负，接触点之外严格为正。

### 7.4 剩余小半径：连续区间验证

余下的 \(A:[0,10]\)、\(B:[0,7]\)、\(R:[0,3/2]\) 共用 9472 个有理闭区间验证。在每个真接触点半径 \(1/8\) 内，验证最终 \(G_j''>0\)，再结合精确的 \(G_j(m)=G_j'(m)=0\)。其余区间直接验证最终 \(G_j>0\)。

保守舍入后的最小严格余量如下：

| 通道 | 非接触邻域中的值下界 | 接触邻域的二阶导下界 |
|---|---:|---:|
| A | \(7.13\times10^{-10}\) | \(8.71\times10^{-8}\) |
| B | \(1.45\times10^{-4}\) | \(1.39\times10^{-2}\) |
| R | \(2.04\times10^{-4}\) | \(5.45\times10^{-3}\) |

所有区间都对整个区间作有向包含，不以网格点推断中间符号。原子的可去极点用 sinc 的严格局部展开处理；源函数原有有理根保持不变。

至此

\[
\boxed{A(s),B(s),R(s)\ge0\quad\text{对所有 }s\ge0.}
\tag{7.9}
\]

## 8. 为什么原点的值精确等于正方值

定义物理函数上的采样泛函

\[
\mathcal L(\mathbf F)=\sum_{q\in E}A(q)+\sum_{q\in O}B(q)+\sum_{q\in H}R(q).
\tag{8.1}
\]

此处必须对物理 Schwartz 函数使用 Poisson，不能对归一化的 \(G_j\) 使用它。

三类点梳满足

\[
\widehat\mu_E=\tfrac12(\mu_E+\mu_O+\mu_H),\quad
\widehat\mu_O=\tfrac12(\mu_E+\mu_O-\mu_H),\quad
\widehat\mu_H=\mu_E-\mu_O.
\tag{8.2}
\]

这与 \(\mathsf J\) 恰好给出

\[
\mathcal L(\mathsf J\widehat{\mathbf U})=-\mathcal L(\mathbf U),
\qquad
\mathcal L(\mathbf F)=\mathcal L(\mathbf F_0).
\tag{8.3}
\]

而

\[
\mathcal L(\mathbf F_0)
=b_\square+\frac12J_\square-\sum_n\mu_nM_n^\square.
\tag{8.4}
\]

正方半对角双态的混合 Taylor 矩满足

\[
M_{4r+2}^\square=M_{4r+3}^\square=0.
\tag{8.5}
\]

其原因是：对任何中心，两个平方 theta 截面的相对变量乘积属于同一个度二 theta 空间；四分之一旋转在由零阶和一阶 Taylor 系数给出的坐标上具有特征值 \(1,i\)。只有 \(0,1\pmod4\) 的 Taylor 次数能够出现。原稿 `cent:selection` 给出这一证明；本轮对全部非零 \(\mu_n\) 的阶数做了精确输入核验。

所以 (8.4) 等于 \(D_{\rm sq}(1/2)\)。全部非零正方壳层又已精确插值为零，于是 (8.1) 只剩

\[
\boxed{A(0)=D_{\rm sq}(1/2).}
\tag{8.6}
\]

这个等式由 Poisson 恒等式和精确无限接触推出，没有数值误差项，也没有另行把原点作为额外方程强加到核心。

## 9. 从证书到无周期限制的最终结论

(3.4)、(6.1) 保证精确 Fourier 等式；第 7 节保证全局非负；第 8 节保证正确原点值。代入第 2 节的物理恒等式即得 (1.1)。因此所有 \(N\) 都有

\[
D_N(1/2)\ge D_{\rm sq}(1/2).
\]

两磁通共同胞上的半对角正方双态达到该值，所以

\[
D_*\!(1/2)=\inf_{N\ge1}D_N(1/2)=D_{\rm sq}(1/2).
\]

原稿的 periodization 定理给出 \(D_{\rm st}=D_*\)，故无限体积结论同步成立。即使从任意无限平面双场出发，周期化只用于传递一个已经对所有磁通成立的统一下界，并没有给候选场施加周期或 Bloch 支撑限制。

## 10. 复核文件与验证路线

统一命令：

```bash
python verify_exact_certificate.py
```

它重新编译并运行全部有向区间验证器，再运行精确整数、有理数和连续覆盖检查。需要 Linux 上的 Python 3、C++17 编译器、GMP、MPFR、MPFI；验证过程不需要 NumPy、SciPy 或数值优化器。

快速复核已记录的区间数据，可运行：

```bash
python verify_exact_certificate.py --recorded
```

此模式只重做精确代数与整数门槛，不重新生成 MPFI 包络；日志会明确区分两种模式。

| 证明环节 | 文件 |
|---|---|
| 精确三角乘积、谱宽和节点势垒 | `atomic_trigonometric_constants_proof.md`、`verify_atomic_trigonometric_constants.py` |
| 固定核心逆及无限交叉列 | `rigorous_core/core_inverse_proof.md`、对应 C++ 与整数验证器 |
| 无限尾、\(s\ge32\) 正性、完整系数扰动 | `atomic_homogeneous_tail_bound.md`、`verify_atomic_homogeneous_tail.py` |
| 齐次方向的 1244 个连续区间 | `homogeneous_compact_sign_proof.md`、`verify_homogeneous_sign_budget.py` |
| 旧种子 Fourier 精确投影 | `old_seed_projection_budget.md` |
| 旧种子全部接触数据、原根误差、曲率尾 | `rigorous_glue/seed_tail_proof.md`、相应验证器与记录 |
| 小半径拼接 | `rigorous_glue/low_glue_proof.md`、`verify_low_glue_mpfi.cpp` |
| 上半轴拼接的精确预算 | `rigorous_glue/verify_high_glue_budgets.py`、`high_glue_bounds.json` |
| 原始数据与代码输入的同一性 | `rigorous_core/verify_input_identities.py`、`rigorous_glue/verify_old_seed.py` |
| 独立余项及全局逻辑复核 | `homogeneous_sign_independent_audit.md`、`global_certificate_independent_audit.md`、`independent_closing_review.md` |
| 统一重建结果与关键输出摘要 | `EXACT_CERTIFICATE_VERIFICATION.json`、`verification_logs/` |

原始正种子的 JSON 与原稿相关定义一并保留于证明包。最终新证书的无限系数不以一张浮点表为定义；其定义是第 5 节的唯一 \(\ell^1\) 解。因此本轮计算只负责证明可逆性及符号所需的严格有限门槛，精确等号来自线性代数、收敛级数和 Poisson 恒等式。
