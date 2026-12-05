[← Back](../README.md) | [English](00-paper-map-en.md) | [Japanese](00-paper-map.md)

# Map from the paper to Lean

Target paper: T. Arai, *An ordinal analysis of Π_N-Collection*, [arXiv:2311.12459v4](https://arxiv.org/abs/2311.12459).
Numbers are the paper's. [4] is T. Arai, *Wellfoundedness proof with the maximal distinguished set* ([arXiv:2211.08619](https://arxiv.org/abs/2211.08619)).

## Status

| Paper | Content | Lean | Status |
| --- | --- | --- | --- |
| Def 3.1 | strongly critical numbers | `PiNColl.IsStronglyCritical` | done |
| Def 3.1 | $`\theta_b(\xi)`$, $`\tilde\varphi_b(\xi;\Lambda)`$, $`\tilde\theta_b(\xi;\Lambda)`$ | `theta`, `phiT`, `thetaT` | done |
| Def 3.1 | $`\theta_{c\dot+\omega^b}=\theta_c\circ\theta_{\omega^b}`$ | `theta_add_opow`, `thetaT_add_opow` | done |
| Def 3.2 | hd, tl, segments, $`\tilde\theta_{-c}`$ | `hd`, `tl`, `IsSegment`, `thetaInv` | done (reading 1 below) |
| Prop 3.5.1 | $`\zeta\le\xi\Rightarrow\tilde\theta_{-c}(\zeta)\le\tilde\theta_{-c}(\xi)`$ | `thetaInv_mono` | done |
| Prop 3.5.2 | $`\tilde\theta_c(\tilde\theta_{-c}(\zeta))\le\zeta`$ | `thetaT_thetaInv_le` | done (correction 2 below) |
| Def 3.4 | finite functions, $`f\lt^c_\Lambda\xi`$ | `FinFun`, `IsFinFun`, `FinLt` | done |
| Prop 3.6 | $`f\lt^c_\Lambda\xi\le\zeta\Rightarrow f\lt^c_\Lambda\zeta`$ | `FinLt.mono` | done |
| Def 3.24 | irreducible finite functions | `FinIrred` | definition only |
| Def 3.25 | $`f\lt^b_{lx}g`$ | `LxLt` | definition only |
| Def 3.28 | $`\rho\prec\sigma`$ | `Term.prec`, `prec_iff_transGen` | done |
| Def 3.29 | $`\alpha^{\dagger\vec i}`$, $`\vec i\le i`$ | `Term.dags`, `Term.DagSeqLe` | done |
| Prop 3.32.1, 3.32.2 | the levels of $`SSt_i`$ and $`LSt_i`$ read off the syntax | `Term.sstLevel`, `Term.lstLevel` | definition only |
| Def 3.31 | terms (syntax) | `Term`, `FTerm` | definition only |
| §3.4 | normal forms with $`+`$ and $`\varphi`$, and their comparison | `Term.NF`, `Term.cmpA`, `cmpA_eq_compare` | done (4 below) |
| §3.4 | a linear order on atoms gives a linear order on terms | `cmpA_swap`, `cmpA_eq_iff`, `cmpA_trans` | done (4 below) |
| Def 3.1 (on terms) | $`\alpha+\beta`$, $`\omega^\alpha`$, $`\varphi_x(y)`$, $`\Lambda\cdot\xi`$, $`\Lambda^\xi`$, $`\tilde\theta_b(\xi;\Lambda)`$ computed on terms in normal form | `addT`, `opowT`, `phiNT`, `mulAtom`, `powAtom`, `thetaTT` (`*_spec`) | done (5 below) |
| Def 3.2 (on terms) | $`\log_\Lambda`$, hd, tl and segments computed on terms in normal form | `logAtom`, `hdT`, `tlT`, `segsT` (`*_spec`) | done (5 below) |
| Def 3.4 (on terms) | a finite function as an increasing list of pairs; decides $`f \lt^c_\Lambda \xi`$ | `finLtT` (`finLtT_spec`) | done (5 below) |
| Def 3.25, 3.33–3.35 | the order $`\lt`$ on $`OT(I_N)`$ (executable definition) | `Term.ltAtom`, `Term.cmpOT` | definition only, tested (6 below) |
| Def 3.35 | `ltAtom` satisfies the recursion of Def 3.35 (no comparison is cut off) | `Term.ltAtom_eq` | done (6 below) |
| Def 3.24, 3.30, 3.31, 3.33 | $`\alpha \in OT(I_N)`$, $`p_0`$, $`M_\alpha`$, the collapse $`\alpha[\rho/S]`$ (executable definitions) | `Term.inOT`, `Term.p0`, `Term.inM`, `Term.collT` | definition only, tested (6 below) |
| Prop 3.36, 3.38, 3.39, 3.41, Lemma 3.42.1, 3.43 | properties of the order, $`M_\rho`$ and the collapse | — | tested on small terms (6 below); no proof yet |
| Lemma 3.37 | $`(OT(I_N),\lt)`$ is a computable linear order | `Term.isLinOn_inOT_frag`, `Term.isLinOn_inOT_fragS`, `Term.F4.isLinOn_inOT_fragF` | proved on the terms built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N} and † (the fragment of 7 below), on these terms extended by ψ_S with a †-term S as subscript and no finite function (8 below), and on these terms with a finite function {(d, ξ)} allowed on ψ_S (9 below). The general case is tested on small terms (6 below) and not proved yet (no proof in the paper) |
| Def 6.1, Lemma 6.2, 6.3 | $`o_\Lambda(f)`$ | — | not started |
| §6–7 | well-foundedness | — | not started |
| §4–5 | upper bound (Thm 1.1) | — | not started |

Axioms are checked in `PiNColl/Audit.lean`. Every theorem marked done above depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Readings and corrections

### 1. Every $`b_i`$ in a normal form is 1

In the base-$`\Lambda`$ normal form of Def 3.1,

```math
\xi =_{NF} \tilde\theta_{b_m}(\xi_m;\Lambda)\cdot a_m + \cdots + \tilde\theta_{b_0}(\xi_0;\Lambda)\cdot a_0 ,
```

every $`b_i`$ is 1 when $`\xi \lt \varepsilon(\Lambda)`$. The normal form is then the base-$`\Lambda`$ Cantor normal form

```math
\xi = \Lambda^{\zeta_m}\cdot a_m + \cdots + \Lambda^{\zeta_0}\cdot a_0 \quad (\zeta_m \gt \cdots \gt \zeta_0,\ 0 \lt a_i \lt \Lambda).
```

Every term of $`OT(I_N)`$ is below $`\varepsilon(I_N)`$ (Def 3.31.2), so the values of finite functions are as well. The Lean definitions therefore take $`b_i = 1`$:

- $`\mathrm{hd}(\xi) = \Lambda^{\zeta_m}`$, $`\mathrm{tl}(\xi) = \Lambda^{\zeta_0}`$
- $`\mu`$ is a segment of $`\xi`$ $`\iff`$ $`\xi = \mu + r`$ for some $`r`$ with $`\mu = 0`$ or $`r \lt \mathrm{tl}(\mu)`$
- $`\tilde\theta_{-c}(\zeta;\Lambda) = \log_\Lambda^{\,n}(\zeta)`$ for $`c = n \lt \omega`$, and $`0`$ for $`c \ge \omega`$

`thetaInv_of_one_lt` and `thetaInv_of_one_lt_of_log_eq_zero` show that the last definition satisfies the recursive clauses of Def 3.2.2 for $`b = 1`$.

Note: for $`\xi \ge \varepsilon(\Lambda)`$ the normal form of Def 3.1 may not exist. For $`\Lambda = \Gamma_0`$ and $`\xi = \varepsilon_{\Gamma_0+1}`$ we have $`\xi = \Lambda^\xi`$, but no $`b \gt 0`$ gives $`\xi = \tilde\varphi_b(\eta;\Lambda) \gt \eta`$ ($`\tilde\varphi_1(\eta;\Lambda) = \varepsilon_{\Gamma_0\cdot\eta}`$ skips $`\varepsilon_{\Gamma_0+1}`$).

### 2. Prop 3.5.2 needs the hypothesis $`\tilde\theta_{-c}(\zeta;\Lambda) \gt 0`$

The claim $`\tilde\theta_c(\tilde\theta_{-c}(\zeta;\Lambda);\Lambda) \le \zeta`$ fails for $`\zeta = 1`$ and $`c = 2`$:

```math
\tilde\theta_{-2}(1;\Lambda) = 0,\qquad \tilde\theta_2(0;\Lambda) = \Lambda^{\Lambda^0} = \Lambda \gt 1
```

(Lean: `thetaT_thetaInv_counterexample`). The proof of Prop 2.3.3 in [4] tacitly assumes $`\zeta_0 \gt 0`$ in $`\zeta =_{NF} \tilde\theta_{b_0}(\zeta_0)`$. With the hypothesis $`\tilde\theta_{-c}(\zeta;\Lambda) \gt 0`$ the claim holds (Lean: `thetaT_thetaInv_le`). The paper uses Prop 3.5.2 only in the proof of Prop 3.62.2, where $`\tilde\theta_{-d}(\mathrm{tl}(\mu_i)) \gt \alpha_{i+1} \ge 0`$, so the corrected form suffices there.

### 3. An inequality in the proof of Prop 3.6

The proof says there is a segment $`\lambda`$ of $`\zeta`$ with $`\mathrm{tl}(\mu) \lt \mathrm{tl}(\lambda)`$; this should be $`\le`$. For $`\xi = \mu = \Lambda^e\cdot 2`$ and $`\zeta = \Lambda^e\cdot 3`$, $`\mu`$ is not a segment of $`\zeta`$, the only segment $`\lambda \gt \mu`$ is $`\lambda = \zeta`$, and $`\mathrm{tl}(\mu) = \mathrm{tl}(\lambda) = \Lambda^e`$. The proof goes through with $`\le`$ (Lean: `exists_segment_ge`, `FinLt.mono`).

### 4. The arithmetic layer: a comparison that looks only at atoms

The atoms are Ω, $`I_N`$ and the terms headed by ψ, †, $`I_N[\cdot]`$ and $`\cdot[\cdot/\cdot]`$. Atoms denote strongly critical numbers. Every term is built from atoms and 0 by $`+`$ and $`\varphi`$. `Term.eval ι` is the value of a term when each atom $`A`$ has the value $`\iota(A)`$, and `Term.NF ι` is the normal form condition of §3.4

```math
\alpha =_{NF} \alpha_m + \cdots + \alpha_0 \ (\alpha_m \ge \cdots \ge \alpha_0),\qquad \alpha =_{NF} \varphi\beta\gamma \ (\beta, \gamma \lt \varphi\beta\gamma)
```

(each $`\alpha_i`$ is an atom or a φ-term). `Term.cmpA ac` compares two terms using only the comparison `ac` of atoms:

```math
\begin{aligned}
\alpha_1 + \alpha_2 \lt \beta_1 + \beta_2 &\iff \alpha_1 \lt \beta_1 \lor (\alpha_1 = \beta_1 \land \alpha_2 \lt \beta_2) \cr
\alpha_1 + \alpha_2 \lt \beta &\iff \alpha_1 \lt \beta \cr
\varphi\alpha_1\alpha_2 \lt \varphi\beta_1\beta_2 &\iff (\alpha_1 \lt \beta_1 \land \alpha_2 \lt \varphi\beta_1\beta_2) \lor (\alpha_1 = \beta_1 \land \alpha_2 \lt \beta_2) \lor (\alpha_1 \gt \beta_1 \land \varphi\alpha_1\alpha_2 \lt \beta_2) \cr
\varphi\alpha_1\alpha_2 \lt B &\iff \alpha_1 \lt B \land \alpha_2 \lt B
\end{aligned}
```

Here $`\beta`$ in the second line is an atom or a φ-term, and $`B`$ in the fourth line is an atom.

- `cmpA_eq_compare`: if $`\iota(A)`$ is strongly critical for every atom $`A`$, $`\alpha`$ and $`\beta`$ are in normal form, and `ac A B` $`= \mathrm{compare}(\iota(A), \iota(B))`$ for the atoms $`A, B`$ of $`\alpha, \beta`$, then `cmpA ac α β` $`= \mathrm{compare}(\alpha^\iota, \beta^\iota)`$.
- `NFc_iff_NF`: the normal form condition can be written with the comparison `cmpA ac` alone. For $`\beta, \gamma`$ in normal form,
  - $`\beta \lt \varphi\beta\gamma \iff \lnot(\gamma = 0 \land \beta \text{ is an atom})`$
  - $`\gamma \lt \varphi\beta\gamma \iff (\gamma \text{ is an atom} \Rightarrow \gamma \le \beta) \land (\gamma = \varphi\delta\varepsilon \Rightarrow \delta \le \beta)`$
- `exists_interp`: a linear order `ac` on a finite set $`S`$ of atoms is realized by $`\iota(A) = \Gamma_{k(A)}`$, where $`k(A)`$ is the number of atoms of $`S`$ below $`A`$. Hence `cmpA ac` is a linear order on the terms in normal form whose atoms are in $`S`$ (`cmpA_swap`, `cmpA_eq_iff`, `cmpA_trans`).

On $`+`$ and $`\varphi`$ the order of Def 3.35 is this comparison, so what remains is the comparison of atoms (ψ, †, $`I_N[\cdot]`$, $`\cdot[\cdot/\cdot]`$).

### 5. Computing on terms in normal form (Def 3.1, 3.2)

Let $`L`$ be an atom with value $`\Lambda = \iota(L)`$. The functions below take terms in normal form and return terms in normal form. Every comparison is `cmpA ac`, so they depend only on the comparison `ac` of atoms. Each `*_spec` shows: if `ac` agrees with $`\iota`$ on the atoms used, the value is as follows and the result is in normal form.

| Lean | value |
| --- | --- |
| `addT ac α β` | $`\alpha + \beta`$ |
| `phiNT ac x y` | $`\varphi_x(y)`$ |
| `opowT ac α` | $`\omega^\alpha`$ |
| `mulAtom ac L ξ`, `powAtom ac L ξ` | $`\Lambda\cdot\xi`$, $`\Lambda^\xi`$ |
| `thetaTT ac L b ξ` | $`\tilde\theta_b(\xi;\Lambda)`$ |
| `logAtom ac L ξ`, `hdT ac L ξ`, `tlT ac L ξ` | $`\log_\Lambda\xi`$, $`\mathrm{hd}(\xi)`$, $`\mathrm{tl}(\xi)`$ |
| `segsT ac L ξ` | the list of segments of $`\xi`$ |
| `finLtT ac L l c ξ` | whether $`f \lt^c_\Lambda \xi`$ (with $`f`$ the finite function `finFunOf ι l` of the list `l` of pairs) |

They can be computed on terms because of the following facts about ordinals (`PiNColl/Theta/Segment.lean`). Let $`P`$ be one summand of a Cantor normal form, and $`P + R`$ the normal form from $`P`$ on.

```math
\begin{aligned}
&\log_\Lambda x = (\log_\omega x)/\Lambda \cr
&\Lambda^{\log_\Lambda(P+M)} \mid P,\ M \ne 0 \Rightarrow \mathrm{tl}(P+M) = \mathrm{tl}(M) \cr
&\mu \text{ is a segment of } P+R \iff \mu = 0 \lor (\mu = P \land R \lt \mathrm{tl}(P)) \lor (\mu = P+\mu',\ \mu' \ne 0,\ \mu' \text{ a segment of } R)
\end{aligned}
```

### 6. The order of Def 3.35 and $`\alpha \in OT(I_N)`$ as executable definitions

`PiNColl/Notation/Order.lean` computes $`\beta \lt \alpha`$ for atoms (Def 3.35), and `PiNColl/Notation/OT.lean` decides $`\alpha \in OT(I_N)`$ (Def 3.31). Every comparison that Def 3.35 makes for $`(\beta, \alpha)`$ is on a pair with a smaller value of

```math
\mu(x, y) = 3\max(\ell x, \ell y)^2 + \ell x + \ell y ,
```

that is, a smaller $`\max(\ell x, \ell y)`$, or the same max and a smaller sum $`\ell x + \ell y`$. So `ltAtom` is defined by well-founded recursion on $`\mu`$, and a comparison of a pair whose $`\mu`$ is not smaller is cut off (it returns `.eq`). The cut-off never happens (`Term.ltAtom_eq`, `PiNColl/Notation/OrderUnfold.lean`): `ltAtom` satisfies the recursion of Def 3.35 in which the comparisons inside are made by $`\lt`$ itself,

```math
\beta \lt \alpha \iff \beta \ne \alpha \land \bigl(\alpha = I_N \lor (\beta \ne I_N \land \text{one of the cases 1–8 of Def 3.35 holds})\bigr).
```

The proof has two steps. First, `PiNColl/Notation/Congr.lean` shows that the computations on terms in normal form ($`+`$, $`\varphi`$, $`\Lambda^\xi`$, $`\tilde\theta_b`$, tl, segments and so on) look at the comparison of atoms only on the atoms of their arguments. Second, every pair that a case of Def 3.35 compares has a smaller $`\mu`$ than $`(\beta, \alpha)`$. For $`\beta = x_0[\rho/T]`$, $`x_0`$ is shorter than $`\beta`$, because $`\rho`$ occurs in $`\beta`$ and $`T`$ is shorter than $`\rho`$.

The following readings of the paper are used.

1. Collapsed terms. A strongly critical term is a collapsed term $`x_0[\rho/T]`$ when following ψ-subscripts and †-bases reaches $`I_N[\rho]`$ or $`T^{\dagger\vec i}[\rho/T]`$. For nested collapses the outermost one is used, the one whose $`T \in SSt`$ is not a collapsed term. $`x_0`$ is read off the syntax: $`\rho \mapsto T`$, $`I_N[\rho] \mapsto I_N`$, $`T^{\dagger\vec i}[\rho/T] \mapsto T^{\dagger\vec i}`$, and the subterms not containing $`\rho`$ are fixed. This follows the remark after Def 3.34 ($`\alpha \in L(S)`$ iff $`\alpha = \alpha_0[\rho/S]`$ with $`\rho \prec S \le \alpha_0`$), not the clauses of Def 3.34.
2. $`\rho = T[\rho/T]`$ for $`\rho \prec T`$. Used in cases 6 and 8, this decomposition turns the case into the comparison of $`(\beta, \alpha)`$ itself. So it is not used in case 6, and in case 8 not for both sides at once.
3. Case 5(a) is used for every $`\alpha`$: $`\psi_\pi^f(b) \lt \pi \le \alpha`$. Otherwise $`\psi_\Omega(b) \lt \Omega`$ is not derived.
4. Cases 5(c)–(f) also require $`\beta \lt \kappa`$, as 5(b) does. Without it, $`\beta = \psi_{I_N}(I_N)`$ and $`\alpha = \psi_\Omega(\beta)`$ satisfy 5(c), and both $`\beta \lt \alpha`$ and $`\alpha \lt \beta`$ hold. If $`\kappa \le \beta`$ then $`\alpha \lt \kappa \le \beta`$, so the condition removes no true conclusion.
5. Cases 2–4 are used only when neither side is a collapsed term; they assume $`S, T \in St`$. Otherwise, for $`\rho = \psi_{0^{\dagger 1}}(\Omega)`$, case 4(b) gives $`\psi_{0^{\dagger 1}}(I_N) \lt (\psi_{I_N[\rho]}(0))^{\dagger 1}`$ and case 8 gives the opposite.
6. In cases 2 and 4, $`T = 0`$ (that is, $`0^{\dagger i}`$) is allowed.
7. The base of the finite functions of a collapsed $`\psi_\pi^f(b)`$ is $`I_N[\tau]`$ for its innermost marker $`\tau`$ (following "let Λ be the base of finite functions f, g" in the paper for $`N = 1`$).
8. $`p_0`$ of a collapsed term is $`b[\rho/S]`$ (Def 3.33.4), not $`p_0(\beta)`$ (Def 3.30.2(b)).
9. $`C_0(SC(a))`$ in (11) of Def 3.31.5 is closed under $`+`$ and $`\varphi`$ only, so (11) says $`SC(d) \cup SC(\xi) \subset SC(a)`$.
10. In Def 3.31.6, $`d`$ is existentially quantified; it suffices to try $`d \in \{0\} \cup ((\mathrm{supp}(f) \cup \mathrm{supp}(g)) \cap c)`$. $`g_d \le f_d`$ is pointwise (the notation of Def 3.4.1).
11. $`\varphi\beta\gamma \lt \varepsilon(I_N)`$ in Def 3.31.2 is read as $`\beta = 0`$, or $`\beta, \gamma \lt I_N`$.
12. For $`N \ge 2`$, $`M_\rho`$ may contain a term $`T^{\dagger\vec j}`$ with $`T \lt S \lt T^{\dagger\vec j}`$. For $`N = 2`$, $`S = 0^{\dagger 1}`$ and $`\rho = \psi_S(0)`$, we have $`K_\rho(0^{\dagger 2}) = \emptyset`$, so $`0^{\dagger 2} \in C_0(\rho) = M_\rho`$, and $`0^{\dagger 1} \lt 0^{\dagger 2}`$. Def 3.33 gives this term no collapse: 3.33.2 covers $`S^{\dagger\vec i}`$ with $`\vec i \le i + 1`$ only, and 3.33.7 covers $`\tau^{\dagger\vec j}`$ with $`S \lt \tau`$ only. The beginning of Def 3.33 says that the collapse is defined on all of $`M_\rho`$, so Def 3.31.8 is extended here: for such $`T^{\dagger\vec j} \in M_\rho`$, $`T^{\dagger\vec j}[\rho/S]`$ is a term too, and it is the collapse of $`T^{\dagger\vec j}`$. Without the extension the image of $`0^{\dagger 2}`$ is $`0^{\dagger 2}`$ itself, and Lemma 3.42.1 fails: $`0^{\dagger 2} \lt I_N`$, but $`I_N[\rho] \lt 0^{\dagger 2}`$ for the images.

Tests (`test/`):

- `OrderChain.lean`: the chain of inequalities that the paper lists after Def 3.33 and its image under a collapse, together with $`\psi_\Omega`$-terms, $`\Omega`$, $`0^{\dagger i}`$ and ψ-terms ordered by $`f \lt^0_{lx} g`$: 32 terms ($`N = 2`$). On all 992 ordered pairs `ltAtom` agrees with the chain and with Def 3.35 computed with fuel $`\ell\beta + \ell\alpha + 1`$, and all 32 terms are in $`OT(I_N)`$.
- `OrderEnum.lean`: all terms of $`OT(I_N)`$ of length at most $`K`$, built from shorter ones; trichotomy and transitivity on the atoms below $`I_N`$. No violation for $`N = 1, K = 8`$ (882 atoms) or $`N = 2, K = 7`$ (865 atoms). The same check for $`N = 1, K = 9`$ (2918 atoms) and $`N = 2, K = 8`$ (2665 atoms) found no violation either (about 15 minutes each, so not in the file).
- `OrderLx.lean`: the terms $`\psi_\pi^g(a)`$ with $`g \ne \emptyset`$ (Def 3.31.6) appear from length about 11, beyond the enumeration. So for $`N = 1`$, $`S = 0^{\dagger 1}`$ and two terms $`\pi = \psi_S^f(I_N \cdot 2)`$, the terms $`\psi_\pi^g(a)`$ are built from $`g`$ of one or two pairs and several $`a`$. No violation of trichotomy or transitivity on the 108 of them in $`OT(I_N)`$. Of the 2794 ordered pairs with the same $`\pi`$ and $`a`$ and different $`g`$, the 1397 with $`\beta \lt \alpha`$ are all decided by $`f \lt^0_{lx} g`$.
- `OrderFam.lean`: the terms of the family of $`S = 0^{\dagger 1}`$ for $`N = 1`$: $`\psi_S^f(b)`$ (77 terms), their children $`\psi_\pi^g(a)`$ (Def 3.31.6, 1045 terms) and grandchildren (1320 terms). On every ordered pair of a sample of 373 terms, the order is the tree order at the end of 9. On a sample of 9158 pairs with a common subscript, the order is decided by cases 5(b), 5(c) and 5(e) with K on the arguments only.

- `Props.lean`: Prop 3.36, 3.38, 3.39, 3.41 and Lemma 3.42.1, 3.43 on the terms of $`OT(I_N)`$ of length at most $`K`$, and trichotomy and transitivity on the atoms together with the collapses $`\beta[\rho/S]`$. No counterexample to the propositions and lemmas for $`N = 1, K = 6`$ or $`N = 2, K = 5`$, and none with the collapses for $`N = 1, K = 5`$ or $`N = 2, K = 5`$ (in the file, about 150 s). The check with the collapses also finds none for $`N = 1, K = 6`$ (821 atoms; about 6 minutes, so not in the file).

Readings 4 and 5 were found by `OrderEnum.lean`, and reading 12 by `Props.lean`.

### 7. Lemma 3.37 on the fragment with ψ_Ω, ψ_{I_N} and †

The paper gives no proof of Lemma 3.37. The order is read off the large cardinal interpretation of §3.1–3.3, and Lean cannot construct those cardinals. So the lemma must be proved on terms. It is proved first on a fragment (`PiNColl/Notation/LinearDag.lean`).

The fragment consists of the terms built from 0, $`\Omega`$, $`I_N`$, $`+`$, $`\varphi`$, $`\psi_\Omega`$, $`\psi_{I_N}`$ (with no finite function) and $`S^{\dagger j}`$. Here $`S^{\dagger j}`$ needs $`0 \lt j \le N`$ for $`S = 0`$ and $`S = \psi_{I_N}(a)`$, and $`0 \lt j \le i`$ for $`S = T^{\dagger i}`$ (Def 3.31.8). `Term.Frag N x` states that x is such a term and satisfies the conditions of Def 3.31 that concern it: the normal form conditions, and $`K_\alpha(a) \lt a`$ for $`\alpha = \psi_\sigma(a)`$. Every term of $`OT(I_N)`$ built from these symbols satisfies `Frag` (`Frag_of_inOT`). On this fragment Def 3.35 uses the cases 1, 2, 3, 5(a) and 5(b) only. The atoms are ordered by level, and terms with the same subscript $`\sigma \in \{\Omega, I_N\}`$ compare as follows, with $`\alpha = \psi_\sigma(a)`$ and $`\beta = \psi_\sigma(b)`$:

```math
\psi_\Omega(b) \lt \Omega \lt \{\psi_{I_N}(a), S^{\dagger j}\} \lt I_N, \qquad \beta \lt \alpha \iff (b \lt a \land K_\alpha(b) \lt a) \lor (a \lt b \land b \le K_\beta(a)).
```

Every atom on the level of $`I_N`$ is $`x = B^{\dagger \vec i}`$ with $`B = 0`$ or $`B = \psi_{I_N}(b)`$ and a sequence $`\vec i`$ (`Term.dagBase`, `Term.dagSeq`; $`\vec i`$ is empty for $`x = B`$). The cases 2 and 3 give (`Term.ltAtom_L2`)

```math
B^{\dagger \vec i} \lt C^{\dagger \vec k} \iff B \lt C \lor (B = C \land \vec i \lt_{lex} \vec k),
```

where $`\lt_{lex}`$ is the lexicographic order of sequences, with a proper initial segment below the longer sequence. The proof uses that the sequences are non-increasing (the condition of Def 3.31.8). For example, for $`i \lt k`$ case 2 says $`T^{\dagger i} \lt S^{\dagger k} \iff T \lt S^{\dagger k}`$. Every term of the sequence of $`S^{\dagger k}`$ is at least $`k \gt i`$, so appending $`i`$ to the sequence of $`T`$ does not change its comparison with the sequence of $`S^{\dagger k}`$.

Proved:

- `Term.isLinOn_inOT_frag`: the comparison of atoms is a linear order on every finite set of atoms of $`OT(I_N)`$ built from these symbols. `Term.isLinOn_Frag` states the same for the atoms of the fragment.
- Corollaries: the comparison `cmpOT` of terms of the fragment is antisymmetric (`cmpOT_swap_Frag`), returns `.eq` only on equal terms (`cmpOT_eq_iff_Frag`), and is transitive (`cmpOT_trans_Frag`).
- `Term.ltAtom_L2`: the formula above for the level of $`I_N`$.
- `Notation/Linear.lean`: the first facts on the atoms of all of $`OT(I_N)`$. $`\lt`$ is irreflexive (`ltAtom_irrefl`), $`I_N`$ is the largest atom (`ltAtom_IN`, `IN_ltAtom`), and $`\psi_\kappa^f(a) \lt \kappa`$ (`ltAtom_psi_sub`).

The structure of the proof. $`x \sqsubseteq_\sigma c`$ means that the ψ-term $`x`$ occurs in $`c`$ through $`+`$, $`\varphi`$, the arguments of $`\psi_\tau`$ with $`\tau \ge \sigma`$, and the bases of †-terms (`Term.OccT`), and $`|x|`$ is the length of $`x`$.

- The outer induction is on the largest length $`n`$ (`LinLe N n`). Trichotomy and asymmetry at length $`n + 1`$ follow from linearity up to length $`n`$ alone. For ψ-terms with the same subscript (`LinLe.triPsi`), the comparison of $`b`$ and $`a`$ reduces to the arithmetic layer (`cmpA_swap` and others), and exactly one of $`K_\alpha(b) \lt a`$ and $`a \le K_\alpha(b)`$ holds. On the level of $`I_N`$ with a †-term (`LinLe.triLe`), `ltAtom_L2` reduces the comparison to the bases and to $`\lt_{lex}`$. The bases are 0 or $`\psi_{I_N}`$-terms of length at most $`n + 1`$.
- Atoms of different levels compare by level (`lt_of_lv`).
- Transitivity is proved together with three more lemmas, by induction on a measure $`\mu`$ (`ik_all`). Let $`\gamma = \psi_\sigma(c)`$, $`\beta = \psi_\sigma(b)`$ and $`\alpha = \psi_\sigma(a)`$. Each lemma uses the others only with a smaller $`\mu`$.
  - CB, $`\mu = 2|\beta|`$: if $`\beta \in OT`$ and $`x = \psi_\sigma(y) \sqsubseteq_\sigma b`$, then $`x \lt \beta`$.
  - Sub1, $`\mu = |\gamma| + |\beta|`$: if $`x = \psi_\sigma(y) \sqsubseteq_\sigma c`$ and $`\gamma \lt \beta`$, then $`x \lt \beta`$.
  - Sub2, $`\mu = |\gamma| + |\beta|`$: if $`\gamma \lt w = \psi_\sigma(z)`$ and $`w \sqsubseteq_\sigma b`$, then $`\gamma \lt \beta`$.
  - Tr, $`\mu = |\gamma| + |\beta| + |\alpha|`$: if $`\gamma \lt \beta \lt \alpha`$, then $`\gamma \lt \alpha`$.
- Tr for three atoms on the level of $`I_N`$, one of them a †-term: by `ltAtom_L2` and Tr for their bases. The base of a †-term is shorter than the term, so the bases have a smaller $`\mu`$.
- The second clause of 5(b) (`LinLe.w2`): if $`\gamma \lt \beta`$ by the second clause, then some $`\psi_\sigma(z) \sqsubseteq_\sigma b`$ is not below $`\gamma`$. The witness $`t \in K_\gamma(b)`$ of the second clause ($`c \le t`$) can be the argument of $`\psi_{I_N}(t)`$ when $`\sigma = \Omega`$. Then $`\psi_{I_N}(t)`$ is above $`\alpha`$, so an argument in the form of Sub1 does not apply to it. So the proof uses the first $`\psi_\sigma`$-term on the way from $`b`$ to $`\psi_{I_N}(t)`$. If there is none, the way passes through $`\psi_{I_N}`$-terms and †-terms only, so $`t \in K_\beta(b) \lt b \lt c \le t`$, which is impossible.
- Tr for three ψ-terms with the same subscript has three main cases.
  - $`\gamma \lt \beta`$ by the second clause: by w2 there is a $`p = \psi_\sigma(z) \sqsubseteq_\sigma b`$ with $`\gamma \le p`$. Sub1 gives $`p \lt \alpha`$, and Tr gives $`\gamma \lt \alpha`$, since $`|p| \lt |\beta|`$.
  - $`\beta \lt \alpha`$ by the second clause: by w2 there is a $`p \sqsubseteq_\sigma a`$ with $`\beta \le p`$. Tr gives $`\gamma \lt p`$, and Sub2 gives $`\gamma \lt \alpha`$.
  - Both by the first clause: $`K_\alpha(c) \subseteq K_\beta(c)`$ (by Tr for the atoms $`v`$ of $`c`$ below $`\beta`$), and transitivity of the arithmetic layer.
- The structure of K. Here $`X`$ is a ψ-term with the subscript $`\sigma`$, and no ψ-term with a higher subscript is below $`X`$. $`K_X`$ passes through a †-term $`S^{\dagger j}`$ that is not below $`X`$ into $`S`$. For $`X = \psi_{I_N}(c)`$, $`S^{\dagger j} \lt X \iff S \lt X`$ (case 3), so the base of a †-term below $`X`$ contains a $`\psi_{I_N}`$-term below $`X`$ on the way (`reach_below`). For $`X = \psi_\Omega(c)`$, no †-term is below $`X`$.
  - `Kset_reach`: if $`\psi_\sigma(y) \sqsubseteq_\sigma c`$, then one of the following holds. Some $`\psi_\sigma(z) \sqsubseteq_\sigma c`$ below $`X`$ contains $`\psi_\sigma(y)`$ or is $`\psi_\sigma(y)`$. Or $`y \in K_X(c)`$ and $`K_X(y) \subseteq K_X(c)`$.
  - `Kset_split`: if $`t \in K_X(c)`$, then one of the following holds. $`t`$ is the argument of a ψ-term with a higher subscript, reached through higher subscripts and bases of †-terms only. Or some $`\psi_\sigma(z) \sqsubseteq_\sigma c`$ is not below $`X`$.

Findings:

- By CB and `Kset_split`, if $`\beta = \psi_\sigma(b) \in OT`$, then $`K_\beta(b)`$ is the set of the arguments of the ψ-terms with a higher subscript that are reached from $`b`$ through higher subscripts and bases of †-terms only. For $`\sigma = I_N`$ it is empty.
- $`\psi_\Omega`$ is not monotone on $`OT(I_N)`$. For example $`\psi_\Omega(\Omega+2) \lt \Omega+1`$, but $`\psi_\Omega(\psi_\Omega(\Omega+2)) \gt \psi_\Omega(\Omega+1)`$ (all three terms are in $`OT(I_N)`$). So the comparison does not reduce to a lexicographic comparison of arguments, and the four lemmas above are needed.
- On the level of $`I_N`$, the order is lexicographic in the base and the †-sequence (`ltAtom_L2`). K is used only to compare the bases.

To extend the proof to all of $`OT(I_N)`$, add the terms $`\psi_\pi^f`$ with a subscript $`\pi`$ built over a †-term (Def 3.31.5, 3.31.6), their finite functions, and the collapsed terms. With such subscripts, ψ-terms with different subscripts are no longer compared by level alone (cases 4, 5(c)–(f) and 6–8). So the split into "the same subscript" and "higher subscripts" must be replaced by a split based on the order. Of these, $`\psi_S`$ with no finite function is treated in 8.

### 8. Lemma 3.37 extended to ψ_S with a †-term S as subscript

Lemma 3.37 is proved on the fragment of 7 extended by the terms $`\psi_S(a)`$ with a †-term $`S = T^{\dagger k}`$ as subscript (`PiNColl/Notation/PsiS/`). They have no finite function ($`f = \emptyset`$ in Def 3.31.5). The conditions for $`\psi_S(a) \in OT(I_N)`$ are the following two.

- $`K_S(S, a) \lt a`$.
- If the base of $`S`$ is $`\psi_{I_N}(b)`$, then $`b \lt a`$.

$`\psi_{T^{\dagger k}}(a)^{\dagger j}`$ requires $`0 \lt j \le k - 1`$ (Def 3.31.8). `Term.FragS N x` states that x is a term of this fragment and satisfies these conditions. Every term of $`OT(I_N)`$ built from these symbols satisfies `FragS` (`FragS_of_inOT`).

The atoms on the level of $`I_N`$ are $`\psi_{I_N}(a)`$, $`S^{\dagger j}`$ and $`\psi_S(a)`$. An atom $`x`$ gets a root $`r(x)`$ and a list of steps $`s(x)`$ (`rootS`, `stepsS`). For $`x = 0`$ and $`x = \psi_{I_N}(a)`$, $`r(x) = x`$ and $`s(x)`$ is empty. Otherwise:

```math
\begin{aligned}
r(T^{\dagger j}) &= r(T), & s(T^{\dagger j}) &= s(T)^\frown D_j, \cr
r(x) &= r(T), & s(x) &= s(T)^\frown P_{k-1}(x) \qquad (x = \psi_{T^{\dagger k}}(a)).
\end{aligned}
```

The step $`D_j`$ has height $`2j`$, and the step $`P_k(x)`$ has height $`2k+1`$. Steps are compared by height, and two $`P`$ steps of the same height by the order of their ψ-terms (`StepLt`). The key order $`\lt_{key}`$ (`KeyLtS`) compares the roots, and for equal roots the lists of steps lexicographically, with a proper initial segment below the longer list.

```math
x \lt_{key} y \iff r(x) \lt r(y) \lor \bigl(r(x) = r(y) \land s(x) \lt_{lex} s(y)\bigr)
```

What is proved.

- `Term.isLinOn_inOT_fragS`: on any finite set of atoms of $`OT(I_N)`$ built from these symbols, the comparison of atoms is a linear order. `Term.isLinOn_FragS` is the same claim for the atoms of the fragment.
- Corollaries: on the terms of the fragment, the comparison `cmpOT` is antisymmetric (`cmpOT_swap_FragS`), says equal only for the same term (`cmpOT_eq_iff_FragS`), and is transitive (`cmpOT_trans_FragS`).
- `Term.ltAtom_iff_keyLtS`: for atoms $`x, y`$ on the level of $`I_N`$, $`x \lt y \iff x \lt_{key} y`$.

How the proof is organized. $`\psi_\sigma(y) \sqsubseteq_F c`$ (`OccF`) states that the ψ-term $`\psi_\sigma(y)`$ occurs in $`c`$ through the following. It replaces $`\sqsubseteq_\sigma`$ of 7.

- $`+`$ and $`\varphi`$.
- The arguments of $`\psi_\sigma(\cdot)`$.
- The components of atoms not below $`\sigma`$.
- The links, that is, $`T`$ in $`T^{\dagger j}`$ and in $`\psi_{T^{\dagger k}}(a)`$.

$`|x|`$ is the length of $`x`$.

- The outer induction is on the length $`n`$ (`Full N n`). For atoms of length at most $`n`$, it proves the following three together.
  - The order of atoms is a strict linear order (`LinLeS`).
  - On the level of $`I_N`$, the order of atoms is the key order (`PFle`).
  - CB: if $`\psi_\sigma(e) \sqsubseteq_F a`$, then $`\psi_\sigma(e) \lt \psi_\sigma(a)`$ (`CBle`).
- At length $`n + 1`$ the proof goes in this order.
  - A (`Full.half`): if $`|v| \le n`$, $`q = \psi_\sigma(a)`$ ($`\sigma`$ is $`I_N`$ or a †-term), $`|q| \le n + 1`$ and $`v \lt_{key} q`$, then $`v \lt q`$.
  - B (`Full.cb_succ`): CB at length $`n + 1`$, by induction on the length of $`\psi_\sigma(e)`$.
  - C (`Full.ik_all`): the following four are proved together by induction on a measure $`\mu`$. Each uses the others only where $`\mu`$ is strictly smaller.
    - PF: $`\mu = |x| + |y|`$. $`x \lt y \iff x \lt_{key} y`$.
    - Sub1, Sub2: $`\mu = |\gamma| + |\beta|`$. Sub1 and Sub2 of 7 with $`\sqsubseteq_F`$ in place of $`\sqsubseteq_\sigma`$.
    - Tr: $`\mu = |x| + |y| + |z|`$. If $`x \lt y \lt z`$, then $`x \lt z`$.
  - A, B and C give `Full` at length $`n + 1`$ (`Full.succ`).
- The PF step (`Full.pf_step`) splits into the 9 pairs of kinds of $`x`$ and $`y`$ ($`\psi_{I_N}`$, †-term, $`\psi_S`$).
  - For pairs with a †-term, the comparison of keys after appending a step to a list (`keyLtS_append_low`, `keyLtS_append_high`) reduces the claim to a comparison of links.
  - For pairs with a $`\psi_S`$-term, cases 5(a)–(c) and 7 of Def 3.35 are used. Three estimates of K rule out $`x \lt y`$ by case 5(b) or 5(c) when $`y \lt_{key} x`$. Let $`\gamma = \psi_\sigma(e) \ge q = \psi_\sigma(a)`$ lie on the chain of $`p`$, with $`\gamma \ne p`$. Then:
    - `Full.kitA`: for $`c`$ with $`\gamma`$ on its chain, some $`t \in K_q(c)`$ satisfies $`a \le t`$.
    - `Full.kitE`: $`K_p(\sigma)`$ is empty.
    - `Full.kitL`: $`K_p(a) \lt a`$.
- Sub1, Sub2 and Tr are proved in the same form as in 7, with two differences.
  - $`K_X`$ reaches through links. The hypotheses of `Kset_reachF`, the counterpart of `Kset_reach` of 7, are built from PF and the induction on length (`Full.reachHyp`).
  - In Sub2 with $`\gamma = \psi_\sigma(c) \lt \psi_\sigma(z) \sqsubseteq_F b`$, the way to $`t \in K_\beta(c)`$ may pass an atom $`w`$ below $`\sigma`$ (`below_sub`). By Sub1 and Sub2, every $`\psi_\sigma`$-term on the chain of $`w`$ is below $`\beta`$. Together with $`w \lt \sigma`$, the comparison of keys gives $`w \lt \beta`$ (`famKey`). This contradicts that $`w`$ is not below $`\beta`$.
- Tr for three atoms on the level of $`I_N`$ that are not three ψ-terms with a common subscript: PF moves the claim to keys, and the transitivity of keys (`keyLtS_trans`) is used. The instances of Tr that it needs, for ψ-terms with a common subscript on the chains, have a strictly smaller $`\mu`$.

What was learned.

- On the level of $`I_N`$, the order is lexicographic in the root and the list of steps (`ltAtom_iff_keyLtS`). $`\psi_{T^{\dagger k}}(a)`$ lies between $`T^{\dagger (k-1)}`$ and $`T^{\dagger k}`$.
- The comparison of ψ-terms $`\alpha = \psi_S(a)`$ and $`\psi_S(b)`$ with a common subscript $`S`$ looks at $`K_\alpha(S, b)`$, but $`K_\alpha(S)`$ is empty (`Full.Kset_q_sub`).

To extend the proof to all of $`OT(I_N)`$, the terms $`\psi_S^f`$ with a finite function $`f \ne \emptyset`$, the terms $`\psi_\pi^g`$ of Def 3.31.6 (with a ψ-term $`\pi`$ as subscript) and the collapsed terms must be added. Section 9 adds $`\psi_S^f`$.

### 9. Lemma 3.37 extended to ψ_S^f with a finite function

Lemma 3.37 is proved on the fragment of 8 extended by the terms $`\psi_S^f(a)`$ with a finite function $`f`$ (`PiNColl/Notation/PsiF/`, namespace `Term.F4`). The finite functions of Def 3.31.5 are $`f = \emptyset`$ and $`f = \{(d, \xi)\}`$. Of the conditions for $`\psi_S^f(a) \in OT(I_N)`$, the proof uses the following four.

- $`K_S(\{S, a\} \cup \mathrm{fld}(f)) \lt a`$.
- If the base of $`S`$ is $`\psi_{I_N}(b)`$, then $`b \lt a`$.
- $`0 \lt \xi \lt I_N^2`$.
- $`SC(d) \cup SC(\xi) \subset SC(a)`$ (reading 9 of 6).

`Term.F4.FragS N x` states that x is a term of this fragment and satisfies these conditions and those of 8. Every term of $`OT(I_N)`$ built from these symbols satisfies `FragS` (`Term.F4.FragS_of_inOT`).

What is proved.

- `Term.F4.isLinOn_inOT_fragF`: on any finite set of atoms of $`OT(I_N)`$ built from these symbols, the comparison of atoms is a linear order. `Term.F4.isLinOn_FragS` is the same claim for the atoms of the fragment.
- Corollaries: `cmpOT_swap_FragS`, `cmpOT_eq_iff_FragS`, `cmpOT_trans_FragS` and `ltAtom_iff_keyLtS` (the claims of 8, in the namespace `Term.F4`). The key $`\lt_{key}`$ is the one of 8. Finite functions appear only where two steps $`P_k(x)`$ are compared by the order of their ψ-terms.
- `Term.F4.ltAtom_sib_iff_lexF`: for ψ-terms with a common subscript and a common argument, $`\psi_S^f(a) \lt \psi_S^g(a) \iff f \lt^0_{lx} g`$.

On the finite functions of the fragment, $`f \lt^0_{lx} g`$ (Def 3.25, base $`I_N`$) is the following lexicographic order (`Term.F4.lxLt_iff_lexF`).

```math
\emptyset \lt \{(d, \xi)\}, \qquad
\{(d, \xi)\} \lt \{(d', \xi')\} \iff d \lt d' \lor (d = d' \land \xi \lt \xi')
```

For $`d \lt d'`$, Def 3.25 asks $`tl(\nu) \le \tilde\theta_{d'-d}(\xi'; I_N)`$ for a segment $`\nu`$ of $`\xi`$. Since $`\xi' \ne 0`$ and $`\nu \lt I_N^2`$, $`\tilde\theta_{d'-d}(\xi'; I_N) \ge I_N \ge tl(\nu)`$, so this condition always holds (`Term.lxLt_single`). The comparisons of terms are moved to comparisons of ordinals by interpreting the atoms as strongly critical numbers (`Term.exists_interp`).

How the proof is organized. It differs from 8 in three points.

- Finite functions do not change the estimates of K. From $`SC(d) \cup SC(\xi) \subset SC(a)`$, $`K_X(\mathrm{fld}(f)) \subset K_X(a)`$ (`Term.F4.KsetF_sub`). So $`\mathrm{fld}(f)`$ may be dropped from the conditions on K in cases 5(b) and 5(c) of Def 3.35 (`kLt_fld`, `kGe_fld`). The comparison of siblings with different arguments is the one of 8.
- `Full N n` gets a fourth claim KF (`Term.F4.KFle`): $`K_q(a) \lt a`$ for $`q = \psi_{T^{\dagger k}}^g(a)`$. At length $`n + 1`$ the proof goes in the order A (`Full.half`), B (`Full.cb_succ`), KF (`Full.kf_succ`), C (`Full.ik_all`).
  - The siblings that A compares lie on chains of length at most $`n`$, so KF at length $`n`$ suffices.
  - KF follows from the estimate of B: $`K_q(a) \subset K_\sigma(a) \lt a`$.
- Siblings $`\beta = \psi_\sigma^f(a)`$ and $`\alpha = \psi_\sigma^g(a)`$ with a common argument. By KF, $`K_\alpha(\mathrm{fld}(f)) \subset K_\alpha(a) \lt a`$. So the condition on K in case 5(e) always holds and case 5(f) never applies. The order is $`f \lt^0_{lx} g`$ alone (`Full.sib_lt_iff`). Transitivity for three ψ-terms with a common subscript (`Full.tr_sib`) gets cases where a pair has a common argument.
  - If both pairs have a common argument, the transitivity of $`\lt^0_{lx}`$ (`Term.F4.LexF.trans`) is used.
  - If only one does, the condition on K of case 5(b) is moved with $`K_X(\mathrm{fld}(f)) \subset K_X(a)`$.

What was learned.

- ψ-terms with a common subscript and a common argument are ordered lexicographically by their finite functions. In this fragment case 5(f) never applies.
- Finite functions do not affect the order through K.

To extend the proof to all of $`OT(I_N)`$, the terms $`\psi_\pi^g`$ of Def 3.31.6 (with a ψ-term $`\pi`$ as subscript) and the collapsed terms must be added.

Outlook for the next step (from the test `test/OrderFam.lean`). The ψ-terms $`\pi`$ with $`\pi \prec S`$ form the family of $`S`$. A term $`x`$ of the family has the chain $`[x_m, \dots, x_1, x_0]`$, where $`x_0 = x`$, $`x_{i+1}`$ is the subscript of $`x_i`$, and the subscript of $`x_m`$ is $`S`$.

- The family is ordered as a tree (the Kleene–Brouwer order). If the chain of $`y`$ is a proper initial segment of the chain of $`x`$, then $`x \lt y`$. Otherwise the terms $`u`$ (of $`x`$) and $`v`$ (of $`y`$) at the first index where the chains differ have a common subscript, and $`x \lt y \iff u \lt v`$.
- Terms $`\beta = \psi_\sigma^f(b)`$ and $`\alpha = \psi_\sigma^g(a)`$ with a common subscript are ordered by the rule of 9 also when $`\sigma`$ is a ψ-term. K looks at the arguments only.

```math
\beta \lt \alpha \iff
\bigl(b \lt a \land K_\alpha(b) \lt a\bigr) \lor
\bigl(a \lt b \land b \le K_\beta(a)\bigr) \lor
\bigl(b = a \land f \lt^0_{lx} g\bigr)
```

The keys on the level of $`I_N`$ can stay as in 8. A term $`x`$ of the family gets the step $`P_{k-1}(x)`$ ($`S = T^{\dagger k}`$), and two $`P`$ steps of the same height are compared by the order of the family. What the proof newly needs is the two facts above and lemmas that estimate K from the condition $`K_\pi(k(\alpha)) \lt a`$ of Def 3.31.6 and from (13).
