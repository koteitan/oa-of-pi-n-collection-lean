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
| Lemma 3.37 | $`(OT(I_N),\lt)`$ は計算可能な線形順序 | `Term.isLinOn_OTW` | Ω の断片で証明済み（下の 7）。一般の場合は小さい項で試験済み（下の 6）で、証明はまだ無い（論文に証明なし） |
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

- `Props.lean`：Prop 3.36、3.38、3.39、3.41 と Lemma 3.42.1、3.43 を、長さ $`K`$ 以下の $`OT(I_N)`$ の項で調べる。崩壊の像 $`\beta[\rho/S]`$ を加えた原子の三分律と推移律も調べる。命題と補題は $`N = 1, K = 6`$ と $`N = 2, K = 5`$ で、像を加えた試験は $`N = 1, K = 5`$ と $`N = 2, K = 5`$ で反例が無い（ファイルの中、約 150 秒）。像を加えた試験は $`N = 1, K = 6`$（821 個の原子）でも反例が無い（約 6 分なのでファイルには入れていない）。

読み 4 と 5 は `OrderEnum.lean` で、読み 12 は `Props.lean` で見つけた。

### 7. Lemma 3.37 を Ω の断片で証明する

論文は Lemma 3.37 に証明を付けていない。順序は §3.1–3.3 の大きな基数による解釈から読み取られている。Lean ではその基数を作れないので、項の上で直接証明する必要がある。まず Ω の断片で証明した（`PiNColl/Notation/LinearOmega.lean`）。

Ω の断片は、0、$`\Omega`$、$`+`$、$`\varphi`$、$`\psi_\Omega`$ だけで作る項からなる。`Term.OTW N x` は、x がこの断片の項で、Def 3.31 のうちこの断片に関わる条件を満たすことを表す。条件は正規形の条件と、$`\alpha = \psi_\Omega(a)`$ についての $`K_\alpha(a) \lt a`$ である。この断片の上で Def 3.35 は場合 1、5(a)、5(b) だけを使う。$`\alpha = \psi_\Omega(a)`$、$`\beta = \psi_\Omega(b)`$ として次の通り。

```math
\psi_\Omega(b) \lt \Omega, \qquad \beta \lt \alpha \iff (b \lt a \land K_\alpha(b) \lt a) \lor (a \lt b \land b \le K_\beta(a)).
```

証明したこと。

- `Term.isLinOn_OTW`：断片の原子の有限集合の上で、原子の比較は線形順序である。
- 系：断片の項の上の比較 `cmpOT` は反対称（`cmpOT_swap_OTW`）で、等しいのは同じ項のときだけ（`cmpOT_eq_iff_OTW`）で、推移的（`cmpOT_trans_OTW`）である。
- `Notation/Linear.lean`：一般の $`OT(I_N)`$ の原子についての最初の事実。$`\lt`$ は非反射的（`ltAtom_irrefl`）、$`I_N`$ は最大の原子（`ltAtom_IN`、`IN_ltAtom`）、$`\psi_\kappa^f(a) \lt \kappa`$（`ltAtom_psi_sub`）。

証明の組み立て。$`x \sqsubseteq c`$ は、ψ 項 $`x`$ が $`c`$ の中に $`+`$、$`\varphi`$、ψ の引数を通って現れることを表す（`Term.Occ`）。$`|x|`$ は $`x`$ の長さである。

- 外側は最大の長さ $`n`$ の帰納法である（`LinLe N n`）。長さ $`n + 1`$ の三分律と非対称律は、長さ $`n`$ までの線形性だけで出る（`LinLe.triLe`）。$`b`$ と $`a`$ の比較は算術の層（`cmpA_swap` など）に帰着し、$`K_\alpha(b) \lt a`$ と $`a \le K_\alpha(b)`$ はちょうど一方が成り立つ。
- 推移律は次の 4 つの補題を測度 $`\mu`$ の帰納法で同時に示す（`ik_all`）。どの補題も、ほかの補題を $`\mu`$ が真に小さいところでだけ使う。
  - CB：$`\mu = 2|\beta|`$。$`\beta = \psi_\Omega(b) \in OT`$ かつ $`x \sqsubseteq b`$ なら $`x \lt \beta`$。
  - Sub1：$`\mu = |\gamma| + |\beta|`$。$`\gamma = \psi_\Omega(c)`$、$`x \sqsubseteq c`$、$`\gamma \lt \beta`$ なら $`x \lt \beta`$。
  - Sub2：$`\mu = |\gamma| + |\beta|`$。$`\gamma \lt w`$ かつ $`w \sqsubseteq b`$ なら $`\gamma \lt \beta`$。
  - Tr：$`\mu = |\gamma| + |\beta| + |\alpha|`$。$`\gamma \lt \beta \lt \alpha`$ なら $`\gamma \lt \alpha`$。
- Tr の要点は次の 3 つの場合である。
  - $`\gamma \lt \beta`$ が 5(b) の第 2 の場合のとき：$`\gamma \le w`$ となる $`w \sqsubseteq b`$ がある。Sub1 で $`w \lt \alpha`$ となり、$`|w| \lt |\beta|`$ なので Tr で $`\gamma \lt \alpha`$ が出る。
  - $`\beta \lt \alpha`$ が第 2 の場合のとき：$`\beta \le w`$ となる $`w \sqsubseteq a`$ がある。Tr で $`\gamma \lt w`$ となり、Sub2 で $`\gamma \lt \alpha`$ が出る。
  - 両方が第 1 の場合のとき：$`K_\alpha(c) \subseteq K_\beta(c)`$（$`v \sqsubseteq c`$ について Tr を使う）と、算術の層の推移律で出る。
- K の構造の補題（`Kset_reach`）：$`\psi_\Omega(y) \sqsubseteq c`$ なら、次のどちらかが成り立つ。$`\psi_\Omega(y)`$ を含むか $`\psi_\Omega(y)`$ そのものである ψ 項 $`\psi_\Omega(z) \sqsubseteq c`$ で、$`X`$ より下のものがある。または $`y \in K_X(c)`$ かつ $`K_X(y) \subseteq K_X(c)`$ である。

分かったこと。

- CB から、$`\beta = \psi_\Omega(b) \in OT`$ なら $`b`$ の ψ 部分項はすべて $`\beta`$ より下にあり、$`K_\beta(b) = \emptyset`$ となる。Def 3.31 の条件 $`K_\beta(b) \lt b`$ は、この断片の上ではこれと同値である。
- $`OT(I_N)`$ の上で $`\psi_\Omega`$ は単調ではない。例えば $`\psi_\Omega(\Omega+2) \lt \Omega+1`$ だが、$`\psi_\Omega(\psi_\Omega(\Omega+2)) \gt \psi_\Omega(\Omega+1)`$ である（3 つの項はすべて $`OT(I_N)`$ に入る）。だから比較は引数の辞書式の比較に帰着せず、上の 4 つの補題が要る。

一般の $`OT(I_N)`$ へ広げるには、$`I_N`$ と $`\psi_{I_N}`$、†の項、$`\psi_\kappa^f`$、崩壊の項を加える。CB、Sub1、Sub2 は部分項の関係を通した推移律なので、部分項の種類ごと（ψ の添字 $`\kappa`$、†の底など）に同じ形の補題が要る。
