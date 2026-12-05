[← Back](../README.md) | [English](00-paper-map-en.md) | [Japanese](00-paper-map.md)

# 論文と Lean の対応表

対象論文: T. Arai, *An ordinal analysis of Π_N-Collection*, [arXiv:2311.12459v4](https://arxiv.org/abs/2311.12459)。
番号は論文のもの。[4] は T. Arai, *Wellfoundedness proof with the maximal distinguished set* ([arXiv:2211.08619](https://arxiv.org/abs/2211.08619))。

## 状態

| 論文 | 内容 | Lean | 状態 |
| --- | --- | --- | --- |
| Def 3.1 | 強臨界数 | `PiNColl.IsStronglyCritical` | 済 |
| Def 3.1 | $`\theta_b(\xi)`$, $`\tilde\varphi_b(\xi;\Lambda)`$, $`\tilde\theta_b(\xi;\Lambda)`$ | `theta`, `phiT`, `thetaT` | 済 |
| Def 3.1 | $`\theta_{c\dot+\omega^b}=\theta_c\circ\theta_{\omega^b}`$ | `theta_add_opow`, `thetaT_add_opow` | 済 |
| Def 3.2 | hd, tl, 切片, $`\tilde\theta_{-c}`$ | `hd`, `tl`, `IsSegment`, `thetaInv` | 済（下の読み 1） |
| Prop 3.5.1 | $`\zeta\le\xi\Rightarrow\tilde\theta_{-c}(\zeta)\le\tilde\theta_{-c}(\xi)`$ | `thetaInv_mono` | 済 |
| Prop 3.5.2 | $`\tilde\theta_c(\tilde\theta_{-c}(\zeta))\le\zeta`$ | `thetaT_thetaInv_le` | 済（下の修正 2） |
| Def 3.4 | 有限関数, $`f\lt^c_\Lambda\xi`$ | `FinFun`, `IsFinFun`, `FinLt` | 済 |
| Prop 3.6 | $`f\lt^c_\Lambda\xi\le\zeta\Rightarrow f\lt^c_\Lambda\zeta`$ | `FinLt.mono` | 済 |
| Def 3.24 | 既約な有限関数 | `FinIrred` | 定義のみ |
| Def 3.25 | $`f\lt^b_{lx}g`$ | `LxLt` | 定義のみ |
| Def 3.28 | $`\rho\prec\sigma`$ | `Term.prec`, `prec_iff_transGen` | 済 |
| Def 3.29 | $`\alpha^{\dagger\vec i}`$, $`\vec i\le i`$ | `Term.dags`, `Term.DagSeqLe` | 済 |
| Prop 3.32.1, 3.32.2 | $`SSt_i`$, $`LSt_i`$ の段数を構文から読む | `Term.sstLevel`, `Term.lstLevel` | 定義のみ |
| Def 3.31 | 項（構文） | `Term`, `FTerm` | 定義のみ |
| §3.4 | $`+`$ と $`\varphi`$ の正規形と比較 | `Term.NF`, `Term.cmpA`, `cmpA_eq_compare` | 済（下の 4） |
| §3.4 | 原子の線形順序から項の線形順序 | `cmpA_swap`, `cmpA_eq_iff`, `cmpA_trans` | 済（下の 4） |
| Def 3.1（項の上） | $`\alpha+\beta`$, $`\omega^\alpha`$, $`\varphi_x(y)`$, $`\Lambda\cdot\xi`$, $`\Lambda^\xi`$, $`\tilde\theta_b(\xi;\Lambda)`$ を正規形の項で計算 | `addT`, `opowT`, `phiNT`, `mulAtom`, `powAtom`, `thetaTT`（`*_spec`） | 済（下の 5） |
| Def 3.2（項の上） | $`\log_\Lambda`$, hd, tl, 切片を正規形の項で計算 | `logAtom`, `hdT`, `tlT`, `segsT`（`*_spec`） | 済（下の 5） |
| Def 3.4（項の上） | 有限関数を対の昇順リストで表し、$`f \lt^c_\Lambda \xi`$ を判定 | `finLtT`（`finLtT_spec`） | 済（下の 5） |
| Def 3.25, 3.33–3.35 | $`OT(I_N)`$ 上の順序 $`\lt`$（実行できる定義） | `Term.ltAtom`, `Term.cmpOT` | 定義のみ、試験済み（下の 6） |
| Def 3.35 | `ltAtom` は Def 3.35 の再帰式を満たす（比較の打ち切りは起きない） | `Term.ltAtom_eq` | 済み（下の 6） |
| Def 3.24, 3.30, 3.31, 3.33 | $`\alpha \in OT(I_N)`$, $`p_0`$, $`M_\alpha`$, 崩壊 $`\alpha[\rho/S]`$（実行できる定義） | `Term.inOT`, `Term.p0`, `Term.inM`, `Term.collT` | 定義のみ、試験済み（下の 6） |
| Prop 3.36, 3.38, 3.39, 3.41, Lemma 3.42.1, 3.43 | 順序、$`M_\rho`$、崩壊についての性質 | — | 小さい項で試験済み（下の 6）。証明は未着手 |
| Lemma 3.37 | $`(OT(I_N),\lt)`$ は計算可能な線形順序 | `Term.isLinOn_inOT_frag`, `Term.isLinOn_inOT_fragS`, `Term.F4.isLinOn_inOT_fragF` | 0、Ω、I_N、+、φ、ψ_Ω、ψ_{I_N}、† で作る項（下の 7 の断片）、それに †の項を添字とする ψ_S（有限関数なし）を加えた項（下の 8）、さらに ψ_S に有限関数 {(d, ξ)} を許した項（下の 9）の上で証明済み。一般の場合は小さい項で試験済み（下の 6）で、証明はまだ無い（論文に証明なし） |
| Def 6.1, Lemma 6.2, 6.3 | $`o_\Lambda(f)`$ | — | 未着手 |
| §6–7 | 整礎性 | — | 未着手 |
| §4–5 | 上界（Thm 1.1） | — | 未着手 |

公理は `PiNColl/Audit.lean` で確認する。上の「済」の定理はすべて `propext`, `Classical.choice`, `Quot.sound` だけに依存する。

## 読み方の決定と修正

### 1. 正規形の $`b_i`$ はすべて 1 とする

Def 3.1 の基数 $`\Lambda`$ の正規形

```math
\xi =_{NF} \tilde\theta_{b_m}(\xi_m;\Lambda)\cdot a_m + \cdots + \tilde\theta_{b_0}(\xi_0;\Lambda)\cdot a_0
```

で、$`\xi \lt \varepsilon(\Lambda)`$ ならすべての $`b_i`$ が 1 になる。このとき正規形は基数 $`\Lambda`$ の Cantor 正規形

```math
\xi = \Lambda^{\zeta_m}\cdot a_m + \cdots + \Lambda^{\zeta_0}\cdot a_0 \quad (\zeta_m \gt \cdots \gt \zeta_0,\ 0 \lt a_i \lt \Lambda)
```

と同じである。$`OT(I_N)`$ の項はすべて $`\varepsilon(I_N)`$ より小さい（Def 3.31.2）ので、有限関数の値もそうなる。そこで Lean では $`b_i = 1`$ として定義する。

- $`\mathrm{hd}(\xi) = \Lambda^{\zeta_m}`$, $`\mathrm{tl}(\xi) = \Lambda^{\zeta_0}`$
- $`\mu`$ が $`\xi`$ の切片 $`\iff`$ ある $`r`$ で $`\xi = \mu + r`$ かつ（$`\mu = 0`$ または $`r \lt \mathrm{tl}(\mu)`$）
- $`\tilde\theta_{-c}(\zeta;\Lambda) = \log_\Lambda^{\,n}(\zeta)`$（$`c = n \lt \omega`$ のとき）, $`= 0`$（$`c \ge \omega`$ のとき）

最後の定義が Def 3.2.2 の再帰式（$`b = 1`$ の場合）を満たすことは `thetaInv_of_one_lt` と `thetaInv_of_one_lt_of_log_eq_zero` で示した。

注意: $`\xi \ge \varepsilon(\Lambda)`$ では Def 3.1 の正規形が存在しないことがある。例えば $`\Lambda = \Gamma_0`$, $`\xi = \varepsilon_{\Gamma_0+1}`$ では $`\xi = \Lambda^\xi`$ だが、$`\xi = \tilde\varphi_b(\eta;\Lambda) \gt \eta`$ となる $`b \gt 0`$ がない（$`\tilde\varphi_1(\eta;\Lambda) = \varepsilon_{\Gamma_0\cdot\eta}`$ は $`\varepsilon_{\Gamma_0+1}`$ を飛ばす）。

### 2. Prop 3.5.2 は仮定 $`\tilde\theta_{-c}(\zeta;\Lambda) \gt 0`$ が要る

論文の主張 $`\tilde\theta_c(\tilde\theta_{-c}(\zeta;\Lambda);\Lambda) \le \zeta`$ は $`\zeta = 1`$, $`c = 2`$ で成り立たない。

```math
\tilde\theta_{-2}(1;\Lambda) = 0,\qquad \tilde\theta_2(0;\Lambda) = \Lambda^{\Lambda^0} = \Lambda \gt 1
```

（Lean: `thetaT_thetaInv_counterexample`）。[4] の Prop 2.3.3 の証明は $`\zeta =_{NF} \tilde\theta_{b_0}(\zeta_0)`$ の $`\zeta_0 \gt 0`$ を暗に仮定している。$`\tilde\theta_{-c}(\zeta;\Lambda) \gt 0`$ を仮定すれば成り立つ（Lean: `thetaT_thetaInv_le`）。論文が Prop 3.5.2 を使うのは Prop 3.62.2 の証明だけで、そこでは $`\tilde\theta_{-d}(\mathrm{tl}(\mu_i)) \gt \alpha_{i+1} \ge 0`$ なので修正版で足りる。

### 3. Prop 3.6 の証明の不等号

証明中の「$`\mathrm{tl}(\mu) \lt \mathrm{tl}(\lambda)`$ となる $`\zeta`$ の切片 $`\lambda`$ がある」は $`\le`$ が正しい。例えば $`\xi = \mu = \Lambda^e\cdot 2`$, $`\zeta = \Lambda^e\cdot 3`$ では $`\mu`$ は $`\zeta`$ の切片でなく、$`\mu \lt \lambda`$ となる切片は $`\lambda = \zeta`$ だけで $`\mathrm{tl}(\mu) = \mathrm{tl}(\lambda) = \Lambda^e`$。$`\le`$ で証明は通る（Lean: `exists_segment_ge`, `FinLt.mono`）。

### 4. 算術層: 原子だけを比べる比較

Ω, $`I_N`$ と、ψ, †, $`I_N[\cdot]`$, $`\cdot[\cdot/\cdot]`$ を頭に持つ項を原子と呼ぶ。原子の値は強臨界数である。どの項も原子と 0 から $`+`$ と $`\varphi`$ で作られる。`Term.eval ι` は原子 $`A`$ の値を $`\iota(A)`$ としたときの項の値で、`Term.NF ι` は §3.4 の正規形の条件

```math
\alpha =_{NF} \alpha_m + \cdots + \alpha_0 \ (\alpha_m \ge \cdots \ge \alpha_0),\qquad \alpha =_{NF} \varphi\beta\gamma \ (\beta, \gamma \lt \varphi\beta\gamma)
```

である（$`\alpha_i`$ は原子か φ 項）。`Term.cmpA ac` は原子どうしの比較 `ac` だけを使って二つの項を比べる。

```math
\begin{aligned}
\alpha_1 + \alpha_2 \lt \beta_1 + \beta_2 &\iff \alpha_1 \lt \beta_1 \lor (\alpha_1 = \beta_1 \land \alpha_2 \lt \beta_2) \cr
\alpha_1 + \alpha_2 \lt \beta &\iff \alpha_1 \lt \beta \cr
\varphi\alpha_1\alpha_2 \lt \varphi\beta_1\beta_2 &\iff (\alpha_1 \lt \beta_1 \land \alpha_2 \lt \varphi\beta_1\beta_2) \lor (\alpha_1 = \beta_1 \land \alpha_2 \lt \beta_2) \lor (\alpha_1 \gt \beta_1 \land \varphi\alpha_1\alpha_2 \lt \beta_2) \cr
\varphi\alpha_1\alpha_2 \lt B &\iff \alpha_1 \lt B \land \alpha_2 \lt B
\end{aligned}
```

ここで二行目の $`\beta`$ は原子か φ 項、四行目の $`B`$ は原子。

- `cmpA_eq_compare`: すべての原子 $`A`$ で $`\iota(A)`$ が強臨界数、$`\alpha, \beta`$ が正規形、$`\alpha, \beta`$ の原子 $`A, B`$ で `ac A B` $`= \mathrm{compare}(\iota(A), \iota(B))`$ なら、`cmpA ac α β` $`= \mathrm{compare}(\alpha^\iota, \beta^\iota)`$。
- `NFc_iff_NF`: 正規形の条件は比較 `cmpA ac` だけで書ける。$`\beta, \gamma`$ が正規形なら
  - $`\beta \lt \varphi\beta\gamma \iff \lnot(\gamma = 0 \land \beta \text{ が原子})`$
  - $`\gamma \lt \varphi\beta\gamma \iff (\gamma \text{ が原子} \Rightarrow \gamma \le \beta) \land (\gamma = \varphi\delta\varepsilon \Rightarrow \delta \le \beta)`$
- `exists_interp`: 有限集合 $`S`$ の原子の線形順序 `ac` は $`\iota(A) = \Gamma_{k(A)}`$（$`k(A)`$ は $`S`$ で $`A`$ より小さい原子の数）で実現できる。したがって `cmpA ac` は $`S`$ の原子だけを含む正規形の項の線形順序になる（`cmpA_swap`, `cmpA_eq_iff`, `cmpA_trans`）。

Def 3.35 の順序のうち $`+`$ と $`\varphi`$ の部分はこの比較なので、残る仕事は原子（ψ, †, $`I_N[\cdot]`$, $`\cdot[\cdot/\cdot]`$）どうしの比較である。

### 5. 正規形の項の上の計算（Def 3.1, 3.2）

$`L`$ を値 $`\Lambda = \iota(L)`$ の原子とする。次の関数は正規形の項を受け取り正規形の項を返す。比較はすべて `cmpA ac` で行うので、原子の比較 `ac` だけに依存する。各 `*_spec` は、`ac` が使う原子の上で $`\iota`$ と一致すれば、値が次のとおりで、結果が正規形であることを示す。

| Lean | 値 |
| --- | --- |
| `addT ac α β` | $`\alpha + \beta`$ |
| `phiNT ac x y` | $`\varphi_x(y)`$ |
| `opowT ac α` | $`\omega^\alpha`$ |
| `mulAtom ac L ξ`, `powAtom ac L ξ` | $`\Lambda\cdot\xi`$, $`\Lambda^\xi`$ |
| `thetaTT ac L b ξ` | $`\tilde\theta_b(\xi;\Lambda)`$ |
| `logAtom ac L ξ`, `hdT ac L ξ`, `tlT ac L ξ` | $`\log_\Lambda\xi`$, $`\mathrm{hd}(\xi)`$, $`\mathrm{tl}(\xi)`$ |
| `segsT ac L ξ` | $`\xi`$ の切片のリスト |
| `finLtT ac L l c ξ` | $`f \lt^c_\Lambda \xi`$ の真偽（$`f`$ は対のリスト `l` の有限関数 `finFunOf ι l`） |

項の上で計算できる理由は、次の順序数の事実（`PiNColl/Theta/Segment.lean`）である。$`P`$ を Cantor 正規形の一つの項、$`P + R`$ をその後の残りまで含めたものとする。

```math
\begin{aligned}
&\log_\Lambda x = (\log_\omega x)/\Lambda \cr
&\Lambda^{\log_\Lambda(P+M)} \mid P,\ M \ne 0 \Rightarrow \mathrm{tl}(P+M) = \mathrm{tl}(M) \cr
&\mu \text{ が } P+R \text{ の切片} \iff \mu = 0 \lor (\mu = P \land R \lt \mathrm{tl}(P)) \lor (\mu = P+\mu',\ \mu' \ne 0,\ \mu' \text{ が } R \text{ の切片})
\end{aligned}
```

### 6. Def 3.35 の順序と $`\alpha \in OT(I_N)`$ を実行できる定義として書く

`PiNColl/Notation/Order.lean` は原子どうしの $`\beta \lt \alpha`$（Def 3.35）を計算し、`PiNColl/Notation/OT.lean` は $`\alpha \in OT(I_N)`$（Def 3.31）を判定する。Def 3.35 が $`(\beta, \alpha)`$ のために行う比較は、どれも次の量がより小さい対についてのものである。

```math
\mu(x, y) = 3\max(\ell x, \ell y)^2 + \ell x + \ell y
```

つまり $`\max(\ell x, \ell y)`$ が小さいか、それが同じで和 $`\ell x + \ell y`$ が小さい。そこで `ltAtom` は $`\mu`$ についての整礎な再帰で定義し、$`\mu`$ が小さくない対の比較は打ち切る（`.eq` を返す）。打ち切りは実際には起きない（`Term.ltAtom_eq`、`PiNColl/Notation/OrderUnfold.lean`）。つまり `ltAtom` は、内側の比較にも順序 $`\lt`$ そのものを使う Def 3.35 の再帰式を満たす。

```math
\beta \lt \alpha \iff \beta \ne \alpha \land \bigl(\alpha = I_N \lor (\beta \ne I_N \land \text{Def 3.35 の場合 1–8 のどれかが成り立つ})\bigr)
```

証明は二段である。まず `PiNColl/Notation/Congr.lean` で、正規形の項の上の計算（$`+`$, $`\varphi`$, $`\Lambda^\xi`$, $`\tilde\theta_b`$, tl, 切片など）が、原子の比較を引数の原子の上でしか見ないことを示す。次に、Def 3.35 の各場合が比べる対の $`\mu`$ が $`\mu(\beta, \alpha)`$ より小さいことを示す。$`\beta = x_0[\rho/T]`$ の $`x_0`$ は $`\beta`$ より短い。$`\rho`$ が $`\beta`$ に現れ、$`T`$ は $`\rho`$ より短いからである。

論文の読み方として次を決めた。

1. 崩壊した項。強臨界な項は、ψ の添字と † の土台をたどって $`I_N[\rho]`$ か $`T^{\dagger\vec i}[\rho/T]`$ に行き着くとき、崩壊した項 $`x_0[\rho/T]`$ とする。崩壊が入れ子のときは一番外のもの、つまり $`T \in SSt`$ が崩壊した項でないものを使う。$`x_0`$ は構文から読む：$`\rho \mapsto T`$, $`I_N[\rho] \mapsto I_N`$, $`T^{\dagger\vec i}[\rho/T] \mapsto T^{\dagger\vec i}`$ とし、$`\rho`$ を含まない部分項は動かさない。これは Def 3.34 の各節ではなく、その後の注意（$`\alpha \in L(S)`$ と、$`\rho \prec S \le \alpha_0`$ である $`\alpha = \alpha_0[\rho/S]`$ が同値）に従う。
2. $`\rho \prec T`$ のとき $`\rho = T[\rho/T]`$ である。この分解を場合 6 と 8 に使うと、その場合は $`(\beta, \alpha)`$ 自身の比較になる。そこで場合 6 では使わず、場合 8 では両側同時には使わない。
3. 場合 5(a) はすべての $`\alpha`$ に使う：$`\psi_\pi^f(b) \lt \pi \le \alpha`$。そうしないと $`\psi_\Omega(b) \lt \Omega`$ が出ない。
4. 場合 5(c)–(f) にも、5(b) と同じく $`\beta \lt \kappa`$ を課す。課さないと $`\beta = \psi_{I_N}(I_N)`$, $`\alpha = \psi_\Omega(\beta)`$ が 5(c) を満たし、$`\beta \lt \alpha`$ と $`\alpha \lt \beta`$ が両方成り立つ。$`\kappa \le \beta`$ なら $`\alpha \lt \kappa \le \beta`$ なので、この条件は正しい結論を消さない。
5. 場合 2–4 は、両側とも崩壊した項でないときだけ使う。これらの場合は $`S, T \in St`$ を仮定している。使うと、$`\rho = \psi_{0^{\dagger 1}}(\Omega)`$ について場合 4(b) から $`\psi_{0^{\dagger 1}}(I_N) \lt (\psi_{I_N[\rho]}(0))^{\dagger 1}`$ が出るが、場合 8 からはその逆が出る。
6. 場合 2 と 4 では $`T = 0`$（つまり $`0^{\dagger i}`$）も許す。
7. 崩壊した $`\psi_\pi^f(b)`$ の有限関数の底は、一番内側の印 $`\tau`$ についての $`I_N[\tau]`$ とする（$`N = 1`$ の論文の "let Λ be the base of finite functions f, g" に従う）。
8. 崩壊した項の $`p_0`$ は $`b[\rho/S]`$ とする（Def 3.33.4）。Def 3.30.2(b) の $`p_0(\beta)`$ ではない。
9. Def 3.31.5 の (11) の $`C_0(SC(a))`$ は $`+`$ と $`\varphi`$ だけで閉じたものとし、(11) を $`SC(d) \cup SC(\xi) \subset SC(a)`$ と読む。
10. Def 3.31.6 の $`d`$ は存在量化されている。$`d \in \{0\} \cup ((\mathrm{supp}(f) \cup \mathrm{supp}(g)) \cap c)`$ だけ試せば足りる。$`g_d \le f_d`$ は各点ごとの比較である（Def 3.4.1 の記法）。
11. Def 3.31.2 の $`\varphi\beta\gamma \lt \varepsilon(I_N)`$ は、$`\beta = 0`$、または $`\beta, \gamma \lt I_N`$ と読む。
12. $`N \ge 2`$ では、$`T \lt S \lt T^{\dagger\vec j}`$ となる $`T^{\dagger\vec j}`$ が $`M_\rho`$ に入ることがある。例えば $`N = 2`$、$`S = 0^{\dagger 1}`$、$`\rho = \psi_S(0)`$ のとき、$`K_\rho(0^{\dagger 2}) = \emptyset`$ なので $`0^{\dagger 2} \in C_0(\rho) = M_\rho`$ であり、$`0^{\dagger 1} \lt 0^{\dagger 2}`$ である。Def 3.33 はこの項の崩壊を定めない。3.33.2 が扱うのは $`\vec i \le i + 1`$ の $`S^{\dagger\vec i}`$ だけで、3.33.7 が扱うのは $`S \lt \tau`$ の $`\tau^{\dagger\vec j}`$ だけである。Def 3.33 の冒頭は崩壊を $`M_\rho`$ 全体で定めるとしているので、ここでは Def 3.31.8 を広げる。そのような $`T^{\dagger\vec j} \in M_\rho`$ について $`T^{\dagger\vec j}[\rho/S]`$ も項とし、これを $`T^{\dagger\vec j}`$ の崩壊とする。広げないと $`0^{\dagger 2}`$ の像が $`0^{\dagger 2}`$ 自身になり、$`0^{\dagger 2} \lt I_N`$ なのに像では $`I_N[\rho] \lt 0^{\dagger 2}`$ となって、Lemma 3.42.1 が成り立たない。

試験（`test/`）。

- `OrderChain.lean`：Def 3.33 の後に論文が挙げる不等式の列とその崩壊の像に、$`\psi_\Omega`$ の項、$`\Omega`$、$`0^{\dagger i}`$、$`f \lt^0_{lx} g`$ で順序が決まる ψ の項を加えた 32 個の項の列（$`N = 2`$）。992 個の順序対すべてで、`ltAtom` が列の順序と一致し、燃料 $`\ell\beta + \ell\alpha + 1`$ で Def 3.35 を計算した結果とも一致する。32 個すべてが $`OT(I_N)`$ に入る。
- `OrderEnum.lean`：長さ $`K`$ 以下の $`OT(I_N)`$ の項を、より短い項から作って全部並べ、$`I_N`$ 未満の原子について三分律と推移律を調べる。$`N = 1, K = 8`$ で 882 個、$`N = 2, K = 7`$ で 865 個の原子について、どちらも破れは無い。同じ方法で $`N = 1, K = 9`$（2918 個）と $`N = 2, K = 8`$（2665 個）も調べ、破れは無かった（それぞれ約 15 分かかるのでファイルには入れていない）。
- `OrderLx.lean`：$`g \ne \emptyset`$ の $`\psi_\pi^g(a)`$（Def 3.31.6）は長さ 11 程度から現れ、上の列挙には入らない。そこで $`N = 1`$, $`S = 0^{\dagger 1}`$ の二つの $`\pi = \psi_S^f(I_N \cdot 2)`$ について、1 個か 2 個の対からなる $`g`$ といくつかの $`a`$ で $`\psi_\pi^g(a)`$ を作った。$`OT(I_N)`$ に入る 108 個の項で三分律と推移律の破れは無い。$`\pi`$ と $`a`$ が同じで $`g`$ が違う順序対 2794 個のうち、$`\beta \lt \alpha`$ となる 1397 個はすべて $`f \lt^0_{lx} g`$ で決まる。
- `OrderFam.lean`：$`N = 1`$、$`S = 0^{\dagger 1}`$ の族の項を作る。$`\psi_S^f(b)`$（77 個）、その子 $`\psi_\pi^g(a)`$（Def 3.31.6、1045 個）、孫（1320 個）である。標本 373 個のすべての順序対で、順序は 9 の末尾の木の順序と一致する。添字が同じ項の標本 9158 組では、順序は K で引数だけを見る場合 5(b)、5(c)、5(e) で決まる。

- `Props.lean`：Prop 3.36、3.38、3.39、3.41 と Lemma 3.42.1、3.43 を、長さ $`K`$ 以下の $`OT(I_N)`$ の項で調べる。崩壊の像 $`\beta[\rho/S]`$ を加えた原子の三分律と推移律も調べる。命題と補題は $`N = 1, K = 6`$ と $`N = 2, K = 5`$ で、像を加えた試験は $`N = 1, K = 5`$ と $`N = 2, K = 5`$ で反例が無い（ファイルの中、約 150 秒）。像を加えた試験は $`N = 1, K = 6`$（821 個の原子）でも反例が無い（約 6 分なのでファイルには入れていない）。

読み 4 と 5 は `OrderEnum.lean` で、読み 12 は `Props.lean` で見つけた。

### 7. Lemma 3.37 を ψ_Ω、ψ_{I_N}、† の断片で証明する

論文は Lemma 3.37 に証明を付けていない。順序は §3.1–3.3 の大きな基数による解釈から読み取られている。Lean ではその基数を作れないので、項の上で直接証明する必要がある。まず断片の上で証明した（`PiNColl/Notation/LinearDag.lean`）。

断片は、0、$`\Omega`$、$`I_N`$、$`+`$、$`\varphi`$、$`\psi_\Omega`$、$`\psi_{I_N}`$（有限関数なし）と $`S^{\dagger j}`$ で作る項からなる。$`S^{\dagger j}`$ には、$`S = 0`$ と $`S = \psi_{I_N}(a)`$ のとき $`0 \lt j \le N`$、$`S = T^{\dagger i}`$ のとき $`0 \lt j \le i`$ が要る（Def 3.31.8）。`Term.Frag N x` は、x がこの断片の項で、Def 3.31 のうちこの断片に関わる条件を満たすことを表す。条件は正規形の条件と、$`\alpha = \psi_\sigma(a)`$ についての $`K_\alpha(a) \lt a`$ である。これらの記号で作る $`OT(I_N)`$ の項はすべて `Frag` を満たす（`Frag_of_inOT`）。この断片の上で Def 3.35 は場合 1、2、3、5(a)、5(b) だけを使う。原子は階層で比べられ、同じ添字 $`\sigma \in \{\Omega, I_N\}`$ の項は、$`\alpha = \psi_\sigma(a)`$、$`\beta = \psi_\sigma(b)`$ として次の通り比べられる。

```math
\psi_\Omega(b) \lt \Omega \lt \{\psi_{I_N}(a), S^{\dagger j}\} \lt I_N, \qquad \beta \lt \alpha \iff (b \lt a \land K_\alpha(b) \lt a) \lor (a \lt b \land b \le K_\beta(a)).
```

$`I_N`$ の階層の原子はどれも、$`B = 0`$ または $`B = \psi_{I_N}(b)`$ と列 $`\vec i`$ を使って $`x = B^{\dagger \vec i}`$ と書ける（`Term.dagBase`、`Term.dagSeq`。$`x = B`$ なら $`\vec i`$ は空）。場合 2 と 3 から次が出る（`Term.ltAtom_L2`）。

```math
B^{\dagger \vec i} \lt C^{\dagger \vec k} \iff B \lt C \lor (B = C \land \vec i \lt_{lex} \vec k)
```

ここで $`\lt_{lex}`$ は列の辞書式順序で、真の始切片は長い列より下とする。証明には列が非増加であること（Def 3.31.8 の条件）を使う。例えば $`i \lt k`$ のとき、場合 2 は $`T^{\dagger i} \lt S^{\dagger k} \iff T \lt S^{\dagger k}`$ である。$`S^{\dagger k}`$ の列の項はどれも $`k`$ 以上で $`i`$ より大きいので、$`T`$ の列に $`i`$ を付け足しても、$`S^{\dagger k}`$ の列との比較は変わらない。

証明したこと。

- `Term.isLinOn_inOT_frag`：これらの記号で作る $`OT(I_N)`$ の原子の有限集合の上で、原子の比較は線形順序である。`Term.isLinOn_Frag` は断片の原子についての同じ主張である。
- 系：断片の項の上の比較 `cmpOT` は反対称（`cmpOT_swap_Frag`）で、等しいのは同じ項のときだけ（`cmpOT_eq_iff_Frag`）で、推移的（`cmpOT_trans_Frag`）である。
- `Term.ltAtom_L2`：$`I_N`$ の階層についての上の式。
- `Notation/Linear.lean`：一般の $`OT(I_N)`$ の原子についての最初の事実。$`\lt`$ は非反射的（`ltAtom_irrefl`）、$`I_N`$ は最大の原子（`ltAtom_IN`、`IN_ltAtom`）、$`\psi_\kappa^f(a) \lt \kappa`$（`ltAtom_psi_sub`）。

証明の組み立て。$`x \sqsubseteq_\sigma c`$ は、ψ 項 $`x`$ が $`c`$ の中に、$`+`$、$`\varphi`$、$`\tau \ge \sigma`$ である $`\psi_\tau`$ の引数、†の項の底を通って現れることを表す（`Term.OccT`）。$`|x|`$ は $`x`$ の長さである。

- 外側は最大の長さ $`n`$ の帰納法である（`LinLe N n`）。長さ $`n + 1`$ の三分律と非対称律は、長さ $`n`$ までの線形性だけで出る。同じ添字の ψ 項では（`LinLe.triPsi`）、$`b`$ と $`a`$ の比較は算術の層（`cmpA_swap` など）に帰着し、$`K_\alpha(b) \lt a`$ と $`a \le K_\alpha(b)`$ はちょうど一方が成り立つ。$`I_N`$ の階層で一方が †の項なら（`LinLe.triLe`）、`ltAtom_L2` で底の比較と $`\lt_{lex}`$ に帰着する。底は 0 か、長さ $`n + 1`$ 以下の $`\psi_{I_N}`$ 項である。
- 階層の違う原子は階層で比べられる（`lt_of_lv`）。
- 推移律は次の 4 つの補題を測度 $`\mu`$ の帰納法で同時に示す（`ik_all`）。$`\gamma = \psi_\sigma(c)`$、$`\beta = \psi_\sigma(b)`$、$`\alpha = \psi_\sigma(a)`$ とする。どの補題も、ほかの補題を $`\mu`$ が真に小さいところでだけ使う。
  - CB：$`\mu = 2|\beta|`$。$`\beta \in OT`$ かつ $`x = \psi_\sigma(y) \sqsubseteq_\sigma b`$ なら $`x \lt \beta`$。
  - Sub1：$`\mu = |\gamma| + |\beta|`$。$`x = \psi_\sigma(y) \sqsubseteq_\sigma c`$ かつ $`\gamma \lt \beta`$ なら $`x \lt \beta`$。
  - Sub2：$`\mu = |\gamma| + |\beta|`$。$`\gamma \lt w = \psi_\sigma(z)`$ かつ $`w \sqsubseteq_\sigma b`$ なら $`\gamma \lt \beta`$。
  - Tr：$`\mu = |\gamma| + |\beta| + |\alpha|`$。$`\gamma \lt \beta \lt \alpha`$ なら $`\gamma \lt \alpha`$。
- $`I_N`$ の階層の 3 つの原子で、どれかが †の項のときの Tr：`ltAtom_L2` と、底についての Tr で出る。†の項の底はその項より短いので、底の $`\mu`$ は真に小さい。
- 5(b) の第 2 の場合（`LinLe.w2`）：$`\gamma \lt \beta`$ が第 2 の場合なら、$`\gamma`$ より下でない $`\psi_\sigma(z) \sqsubseteq_\sigma b`$ がある。第 2 の場合の証人 $`t \in K_\gamma(b)`$（$`c \le t`$）は、$`\sigma = \Omega`$ のとき $`\psi_{I_N}(t)`$ の引数のことがある。$`\psi_{I_N}(t)`$ は $`\alpha`$ より上なので、Sub1 の形の議論に使えない。そこで $`b`$ から $`\psi_{I_N}(t)`$ への道の上で最初の $`\psi_\sigma`$ 項を使う。そういう項が無いなら道は $`\psi_{I_N}`$ 項と †の項だけを通るので、$`t \in K_\beta(b) \lt b \lt c \le t`$ となって矛盾する。
- 同じ添字の 3 つの ψ 項についての Tr の要点は、次の 3 つの場合である。
  - $`\gamma \lt \beta`$ が第 2 の場合のとき：w2 から $`\gamma \le p`$ となる $`p = \psi_\sigma(z) \sqsubseteq_\sigma b`$ がある。Sub1 で $`p \lt \alpha`$ となり、$`|p| \lt |\beta|`$ なので Tr で $`\gamma \lt \alpha`$ が出る。
  - $`\beta \lt \alpha`$ が第 2 の場合のとき：w2 から $`\beta \le p`$ となる $`p \sqsubseteq_\sigma a`$ がある。Tr で $`\gamma \lt p`$ となり、Sub2 で $`\gamma \lt \alpha`$ が出る。
  - 両方が第 1 の場合のとき：$`K_\alpha(c) \subseteq K_\beta(c)`$（$`c`$ の原子 $`v`$ で $`\beta`$ より下のものについて Tr を使う）と、算術の層の推移律で出る。
- K の構造の補題。$`X`$ は添字 $`\sigma`$ の ψ 項で、添字が $`\sigma`$ より上の ψ 項は $`X`$ より下にない。$`K_X`$ は、$`X`$ より下でない †の項 $`S^{\dagger j}`$ を通って $`S`$ に入る。$`X = \psi_{I_N}(c)`$ なら $`S^{\dagger j} \lt X \iff S \lt X`$（場合 3）なので、$`X`$ より下の †の項の底には、道の上に $`X`$ より下の $`\psi_{I_N}`$ 項がある（`reach_below`）。$`X = \psi_\Omega(c)`$ なら、†の項は $`X`$ より下にない。
  - `Kset_reach`：$`\psi_\sigma(y) \sqsubseteq_\sigma c`$ なら、次のどちらかが成り立つ。$`\psi_\sigma(y)`$ を含むか $`\psi_\sigma(y)`$ そのものである $`\psi_\sigma(z) \sqsubseteq_\sigma c`$ で、$`X`$ より下のものがある。または $`y \in K_X(c)`$ かつ $`K_X(y) \subseteq K_X(c)`$ である。
  - `Kset_split`：$`t \in K_X(c)`$ なら、次のどちらかが成り立つ。$`t`$ は、上の添字と †の項の底だけを通って届く、上の添字の ψ 項の引数である。または、$`X`$ より下でない $`\psi_\sigma(z) \sqsubseteq_\sigma c`$ がある。

分かったこと。

- CB と `Kset_split` から、$`\beta = \psi_\sigma(b) \in OT`$ なら、$`K_\beta(b)`$ は、$`b`$ から上の添字と †の項の底だけを通って届く、上の添字の ψ 項の引数の集合である。$`\sigma = I_N`$ なら空である。
- $`OT(I_N)`$ の上で $`\psi_\Omega`$ は単調ではない。例えば $`\psi_\Omega(\Omega+2) \lt \Omega+1`$ だが、$`\psi_\Omega(\psi_\Omega(\Omega+2)) \gt \psi_\Omega(\Omega+1)`$ である（3 つの項はすべて $`OT(I_N)`$ に入る）。だから比較は引数の辞書式の比較に帰着せず、上の 4 つの補題が要る。
- $`I_N`$ の階層の順序は、底と †の列についての辞書式順序である（`ltAtom_L2`）。K は底の比較にだけ使われる。

一般の $`OT(I_N)`$ へ広げるには、†の項の上に作った添字 $`\pi`$ を持つ $`\psi_\pi^f`$（Def 3.31.5、3.31.6）、その有限関数、崩壊の項を加える。この添字があると、添字の違う ψ 項は階層だけでは比べられない（場合 4、5(c)–(f)、6–8）。だから「同じ添字」と「上の添字」への分け方を、順序に基づく分け方に置き換える必要がある。このうち有限関数の無い $`\psi_S`$ は 8 で扱う。

### 8. Lemma 3.37 を †の項を添字とする ψ_S まで広げる

7 の断片に、†の項 $`S = T^{\dagger k}`$ を添字とする $`\psi_S(a)`$ を加えた断片で Lemma 3.37 を証明した（`PiNColl/Notation/PsiS/`）。有限関数は持たない（Def 3.31.5 で $`f = \emptyset`$）。$`\psi_S(a) \in OT(I_N)`$ の条件は次の 2 つである。

- $`K_S(S, a) \lt a`$。
- $`S`$ の底が $`\psi_{I_N}(b)`$ なら $`b \lt a`$。

$`\psi_{T^{\dagger k}}(a)^{\dagger j}`$ には $`0 \lt j \le k - 1`$ が要る（Def 3.31.8）。`Term.FragS N x` は、x がこの断片の項で、これらの条件を満たすことを表す。これらの記号で作る $`OT(I_N)`$ の項はすべて `FragS` を満たす（`FragS_of_inOT`）。

$`I_N`$ の階層の原子は $`\psi_{I_N}(a)`$、$`S^{\dagger j}`$、$`\psi_S(a)`$ である。原子 $`x`$ に根 $`r(x)`$ と段の列 $`s(x)`$ を割り当てる（`rootS`、`stepsS`）。$`x = 0`$ と $`x = \psi_{I_N}(a)`$ では $`r(x) = x`$ で、$`s(x)`$ は空である。ほかは次の通りである。

```math
\begin{aligned}
r(T^{\dagger j}) &= r(T), & s(T^{\dagger j}) &= s(T)^\frown D_j, \cr
r(x) &= r(T), & s(x) &= s(T)^\frown P_{k-1}(x) \qquad (x = \psi_{T^{\dagger k}}(a)).
\end{aligned}
```

段 $`D_j`$ の高さは $`2j`$、段 $`P_k(x)`$ の高さは $`2k+1`$ である。段は高さで比べ、同じ高さの $`P`$ の段は ψ 項の順序で比べる（`StepLt`）。キーの順序 $`\lt_{key}`$（`KeyLtS`）は根を比べ、根が同じなら段の列を辞書式に比べる。真の始切片は長い列より下とする。

```math
x \lt_{key} y \iff r(x) \lt r(y) \lor \bigl(r(x) = r(y) \land s(x) \lt_{lex} s(y)\bigr)
```

証明したこと。

- `Term.isLinOn_inOT_fragS`：これらの記号で作る $`OT(I_N)`$ の原子の有限集合の上で、原子の比較は線形順序である。`Term.isLinOn_FragS` は断片の原子についての同じ主張である。
- 系：断片の項の上の比較 `cmpOT` は反対称（`cmpOT_swap_FragS`）で、等しいのは同じ項のときだけ（`cmpOT_eq_iff_FragS`）で、推移的（`cmpOT_trans_FragS`）である。
- `Term.ltAtom_iff_keyLtS`：$`I_N`$ の階層の原子 $`x, y`$ について $`x \lt y \iff x \lt_{key} y`$ である。

証明の組み立て。$`\psi_\sigma(y) \sqsubseteq_F c`$（`OccF`）は、ψ 項 $`\psi_\sigma(y)`$ が $`c`$ の中に、次のものを通って現れることを表す。7 の $`\sqsubseteq_\sigma`$ に代わるものである。

- $`+`$ と $`\varphi`$。
- $`\psi_\sigma(\cdot)`$ の引数。
- $`\sigma`$ より下でない原子の成分。
- リンク、すなわち $`T^{\dagger j}`$ と $`\psi_{T^{\dagger k}}(a)`$ の $`T`$。

$`|x|`$ は $`x`$ の長さである。

- 外側は長さ $`n`$ の帰納法である（`Full N n`）。長さ $`n`$ 以下の原子について、次の 3 つをまとめて示す。
  - 原子の順序は狭義の線形順序である（`LinLeS`）。
  - $`I_N`$ の階層では、原子の順序はキーの順序と一致する（`PFle`）。
  - CB：$`\psi_\sigma(e) \sqsubseteq_F a`$ なら $`\psi_\sigma(e) \lt \psi_\sigma(a)`$ である（`CBle`）。
- 長さ $`n + 1`$ では次の順に示す。
  - A（`Full.half`）：$`|v| \le n`$、$`q = \psi_\sigma(a)`$（$`\sigma`$ は $`I_N`$ か †の項）、$`|q| \le n + 1`$ のとき、$`v \lt_{key} q`$ なら $`v \lt q`$ である。
  - B（`Full.cb_succ`）：長さ $`n + 1`$ の CB。$`\psi_\sigma(e)`$ の長さの帰納法で示す。
  - C（`Full.ik_all`）：測度 $`\mu`$ の帰納法で次の 4 つを同時に示す。どれも、ほかの主張を $`\mu`$ が真に小さいところでだけ使う。
    - PF：$`\mu = |x| + |y|`$。$`x \lt y \iff x \lt_{key} y`$。
    - Sub1、Sub2：$`\mu = |\gamma| + |\beta|`$。7 の Sub1、Sub2 の $`\sqsubseteq_\sigma`$ を $`\sqsubseteq_F`$ にしたもの。
    - Tr：$`\mu = |x| + |y| + |z|`$。$`x \lt y \lt z`$ なら $`x \lt z`$。
  - A、B、C から長さ $`n + 1`$ の `Full` が出る（`Full.succ`）。
- PF の段階（`Full.pf_step`）は、$`x`$ と $`y`$ の種類（$`\psi_{I_N}`$、†の項、$`\psi_S`$）の組の 9 通りに分ける。
  - †の項を含む組では、列の末尾に段を付け足したときのキーの比較（`keyLtS_append_low`、`keyLtS_append_high`）で、リンクの比較に帰着する。
  - $`\psi_S`$ 項を含む組では、Def 3.35 の場合 5(a)–(c) と 7 を使う。キーで $`y \lt_{key} x`$ なのに場合 5(b)、5(c) で $`x \lt y`$ となることは、K についての 3 つの評価で否定する。$`p`$ の鎖の上に $`p`$ でない $`\gamma = \psi_\sigma(e) \ge q = \psi_\sigma(a)`$ があるとき、次が成り立つ。
    - `Full.kitA`：$`\gamma`$ を鎖に持つ $`c`$ について、$`a \le t`$ となる $`t \in K_q(c)`$ がある。
    - `Full.kitE`：$`K_p(\sigma)`$ は空である。
    - `Full.kitL`：$`K_p(a) \lt a`$。
- Sub1、Sub2、Tr は 7 と同じ形で示す。違いは次の 2 点である。
  - $`K_X`$ はリンクを通って届く。7 の `Kset_reach` に当たる `Kset_reachF` の仮定は、PF と長さの帰納法から作る（`Full.reachHyp`）。
  - Sub2 で $`\gamma = \psi_\sigma(c) \lt \psi_\sigma(z) \sqsubseteq_F b`$ のとき、$`t \in K_\beta(c)`$ への道が $`\sigma`$ より下の原子 $`w`$ を通ることがある（`below_sub`）。$`w`$ の鎖の上の $`\psi_\sigma`$ 項は、Sub1 と Sub2 ですべて $`\beta`$ より下になる。$`w \lt \sigma`$ と合わせると、キーの比較で $`w \lt \beta`$ が出る（`famKey`）。これは $`w`$ が $`\beta`$ より下でないことに反する。
- $`I_N`$ の階層の 3 つの原子が同じ添字の ψ 項の 3 つ組でないときの Tr：PF でキーの比較に移し、キーの推移律（`keyLtS_trans`）を使う。キーの推移律が使う、鎖の上の同じ添字の ψ 項の 3 つ組についての Tr は、$`\mu`$ が真に小さい。

分かったこと。

- $`I_N`$ の階層の順序は、根と段の列についての辞書式順序である（`ltAtom_iff_keyLtS`）。$`\psi_{T^{\dagger k}}(a)`$ は $`T^{\dagger (k-1)}`$ と $`T^{\dagger k}`$ の間にある。
- 同じ添字 $`S`$ の ψ 項 $`\alpha = \psi_S(a)`$ と $`\psi_S(b)`$ の比較は $`K_\alpha(S, b)`$ を見るが、$`K_\alpha(S)`$ は空である（`Full.Kset_q_sub`）。

一般の $`OT(I_N)`$ へ広げるには、有限関数 $`f \ne \emptyset`$ を持つ $`\psi_S^f`$、Def 3.31.6 の $`\psi_\pi^g`$（添字 $`\pi`$ が ψ 項）、崩壊の項を加える必要がある。このうち $`\psi_S^f`$ は 9 で扱う。

### 9. Lemma 3.37 を有限関数を持つ ψ_S^f まで広げる

8 の断片に、有限関数 $`f`$ を持つ $`\psi_S^f(a)`$ を加えた断片で Lemma 3.37 を証明した（`PiNColl/Notation/PsiF/`、名前空間 `Term.F4`）。Def 3.31.5 の有限関数は $`f = \emptyset`$ か $`f = \{(d, \xi)\}`$ である。$`\psi_S^f(a) \in OT(I_N)`$ の条件のうち、証明で使うのは次の 4 つである。

- $`K_S(\{S, a\} \cup \mathrm{fld}(f)) \lt a`$。
- $`S`$ の底が $`\psi_{I_N}(b)`$ なら $`b \lt a`$。
- $`0 \lt \xi \lt I_N^2`$。
- $`SC(d) \cup SC(\xi) \subset SC(a)`$（6 の読み 9）。

`Term.F4.FragS N x` は、x がこの断片の項で、これらの条件と 8 の条件を満たすことを表す。これらの記号で作る $`OT(I_N)`$ の項はすべて `FragS` を満たす（`Term.F4.FragS_of_inOT`）。

証明したこと。

- `Term.F4.isLinOn_inOT_fragF`：これらの記号で作る $`OT(I_N)`$ の原子の有限集合の上で、原子の比較は線形順序である。`Term.F4.isLinOn_FragS` は断片の原子についての同じ主張である。
- 系：`cmpOT_swap_FragS`、`cmpOT_eq_iff_FragS`、`cmpOT_trans_FragS`、`ltAtom_iff_keyLtS`（8 と同じ主張で、名前空間 `Term.F4` にある）。キー $`\lt_{key}`$ は 8 と同じである。有限関数は、段 $`P_k(x)`$ どうしを ψ 項の順序で比べるところにだけ現れる。
- `Term.F4.ltAtom_sib_iff_lexF`：添字と引数が同じ ψ 項について $`\psi_S^f(a) \lt \psi_S^g(a) \iff f \lt^0_{lx} g`$ である。

断片の有限関数の上では、$`f \lt^0_{lx} g`$（Def 3.25、底 $`I_N`$）は次の辞書式順序である（`Term.F4.lxLt_iff_lexF`）。

```math
\emptyset \lt \{(d, \xi)\}, \qquad
\{(d, \xi)\} \lt \{(d', \xi')\} \iff d \lt d' \lor (d = d' \land \xi \lt \xi')
```

$`d \lt d'`$ のとき、Def 3.25 は $`\xi`$ の切片 $`\nu`$ について $`tl(\nu) \le \tilde\theta_{d'-d}(\xi'; I_N)`$ を求める。$`\xi' \ne 0`$ と $`\nu \lt I_N^2`$ から $`\tilde\theta_{d'-d}(\xi'; I_N) \ge I_N \ge tl(\nu)`$ なので、この条件はいつも成り立つ（`Term.lxLt_single`）。項の比較は、原子を強臨界数で解釈して順序数の比較に移して示す（`Term.exists_interp`）。

証明の組み立て。8 との違いは次の 3 点である。

- 有限関数は K の評価を変えない。$`SC(d) \cup SC(\xi) \subset SC(a)`$ から $`K_X(\mathrm{fld}(f)) \subset K_X(a)`$ である（`Term.F4.KsetF_sub`）。だから Def 3.35 の場合 5(b)、5(c) の K の条件で $`\mathrm{fld}(f)`$ を除いてよい（`kLt_fld`、`kGe_fld`）。引数が違う兄弟の比較は 8 と同じになる。
- `Full N n` に 4 つ目の主張 KF を加える（`Term.F4.KFle`）。$`q = \psi_{T^{\dagger k}}^g(a)`$ について $`K_q(a) \lt a`$ である。長さ $`n + 1`$ では、A（`Full.half`）、B（`Full.cb_succ`）、KF（`Full.kf_succ`）、C（`Full.ik_all`）の順に示す。
  - A が比べる兄弟は長さ $`n`$ 以下の鎖の上にあるので、長さ $`n`$ の KF で足りる。
  - KF は B と同じ評価から出る。$`K_q(a) \subset K_\sigma(a) \lt a`$ である。
- 添字と引数が同じ兄弟 $`\beta = \psi_\sigma^f(a)`$ と $`\alpha = \psi_\sigma^g(a)`$ の比較。KF から $`K_\alpha(\mathrm{fld}(f)) \subset K_\alpha(a) \lt a`$ である。よって場合 5(e) の K の条件はいつも成り立ち、場合 5(f) は起きない。順序は $`f \lt^0_{lx} g`$ だけで決まる（`Full.sib_lt_iff`）。同じ添字の 3 つの ψ 項の推移律（`Full.tr_sib`）には、引数が同じ組を含む場合が加わる。
  - 2 つの組がどちらも引数が同じなら、$`\lt^0_{lx}`$ の推移律（`Term.F4.LexF.trans`）を使う。
  - 片方だけなら、場合 5(b) の K の条件を $`K_X(\mathrm{fld}(f)) \subset K_X(a)`$ で付け替える。

分かったこと。

- 添字と引数が同じ ψ 項は、有限関数の辞書式順序で並ぶ。この断片では場合 5(f) は起きない。
- 有限関数は、K を通しては順序に効かない。

一般の $`OT(I_N)`$ へ広げるには、Def 3.31.6 の $`\psi_\pi^g`$（添字 $`\pi`$ が ψ 項）と崩壊の項を加える必要がある。

次の段階の見通し（試験 `test/OrderFam.lean` による）。$`\pi \prec S`$ となる ψ 項 $`\pi`$ を $`S`$ の族と呼ぶ。族の項 $`x`$ の鎖 $`[x_m, \dots, x_1, x_0]`$ を、$`x_0 = x`$、$`x_{i+1}`$ は $`x_i`$ の添字、$`x_m`$ の添字は $`S`$ として定める。

- 族の順序は木の順序（Kleene–Brouwer 順序）になる。$`y`$ の鎖が $`x`$ の鎖の真の始切片なら $`x \lt y`$ である。そうでなければ、鎖が初めて違う位置の項 $`u`$（$`x`$ の側）と $`v`$（$`y`$ の側）は添字が同じで、$`x \lt y \iff u \lt v`$ である。
- 添字が同じ項 $`\beta = \psi_\sigma^f(b)`$ と $`\alpha = \psi_\sigma^g(a)`$ の順序は、$`\sigma`$ が ψ 項でも 9 と同じ規則で決まる。K は引数だけを見る。

```math
\beta \lt \alpha \iff
\bigl(b \lt a \land K_\alpha(b) \lt a\bigr) \lor
\bigl(a \lt b \land b \le K_\beta(a)\bigr) \lor
\bigl(b = a \land f \lt^0_{lx} g\bigr)
```

$`I_N`$ の階層のキーは 8 のままでよい。族の項 $`x`$ の段を $`P_{k-1}(x)`$（$`S = T^{\dagger k}`$）とすれば、同じ高さの $`P`$ の段どうしは族の順序で比べる。証明で新しく要るのは、上の 2 つと、Def 3.31.6 の条件 $`K_\pi(k(\alpha)) \lt a`$ と (13) から K を評価する補題である。
