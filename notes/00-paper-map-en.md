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
| Lemma 3.37 | $`(OT(I_N),\lt)`$ is a computable linear order | `Term.isLinOn_OTW` | proved on the Ω-fragment (7 below). The general case is tested on small terms (6 below) and not proved yet (no proof in the paper) |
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

- `Props.lean`: Prop 3.36, 3.38, 3.39, 3.41 and Lemma 3.42.1, 3.43 on the terms of $`OT(I_N)`$ of length at most $`K`$, and trichotomy and transitivity on the atoms together with the collapses $`\beta[\rho/S]`$. No counterexample to the propositions and lemmas for $`N = 1, K = 6`$ or $`N = 2, K = 5`$, and none with the collapses for $`N = 1, K = 5`$ or $`N = 2, K = 5`$ (in the file, about 150 s). The check with the collapses also finds none for $`N = 1, K = 6`$ (821 atoms; about 6 minutes, so not in the file).

Readings 4 and 5 were found by `OrderEnum.lean`, and reading 12 by `Props.lean`.

### 7. Lemma 3.37 on the Ω-fragment

The paper gives no proof of Lemma 3.37. The order is read off the large cardinal interpretation of §3.1–3.3, and Lean cannot construct those cardinals. So the lemma must be proved on terms. It is proved first on the Ω-fragment (`PiNColl/Notation/LinearOmega.lean`).

The Ω-fragment consists of the terms built from 0, $`\Omega`$, $`+`$, $`\varphi`$ and $`\psi_\Omega`$. `Term.OTW N x` states that x is such a term and satisfies the conditions of Def 3.31 that concern it: the normal form conditions, and $`K_\alpha(a) \lt a`$ for $`\alpha = \psi_\Omega(a)`$. On this fragment Def 3.35 uses the cases 1, 5(a) and 5(b) only. With $`\alpha = \psi_\Omega(a)`$ and $`\beta = \psi_\Omega(b)`$:

```math
\psi_\Omega(b) \lt \Omega, \qquad \beta \lt \alpha \iff (b \lt a \land K_\alpha(b) \lt a) \lor (a \lt b \land b \le K_\beta(a)).
```

Proved:

- `Term.isLinOn_OTW`: the comparison of atoms is a linear order on every finite set of atoms of the fragment.
- Corollaries: the comparison `cmpOT` of terms of the fragment is antisymmetric (`cmpOT_swap_OTW`), returns `.eq` only on equal terms (`cmpOT_eq_iff_OTW`), and is transitive (`cmpOT_trans_OTW`).
- `Notation/Linear.lean`: the first facts on the atoms of all of $`OT(I_N)`$. $`\lt`$ is irreflexive (`ltAtom_irrefl`), $`I_N`$ is the largest atom (`ltAtom_IN`, `IN_ltAtom`), and $`\psi_\kappa^f(a) \lt \kappa`$ (`ltAtom_psi_sub`).

The structure of the proof. $`x \sqsubseteq c`$ means that the ψ-term $`x`$ occurs in $`c`$ through $`+`$, $`\varphi`$ and ψ-arguments (`Term.Occ`), and $`|x|`$ is the length of $`x`$.

- The outer induction is on the largest length $`n`$ (`LinLe N n`). Trichotomy and asymmetry at length $`n + 1`$ follow from linearity up to length $`n`$ alone (`LinLe.triLe`). The comparison of $`b`$ and $`a`$ reduces to the arithmetic layer (`cmpA_swap` and others), and exactly one of $`K_\alpha(b) \lt a`$ and $`a \le K_\alpha(b)`$ holds.
- Transitivity is proved together with three more lemmas, by induction on a measure $`\mu`$ (`ik_all`). Each lemma uses the others only with a smaller $`\mu`$.
  - CB, $`\mu = 2|\beta|`$: if $`\beta = \psi_\Omega(b) \in OT`$ and $`x \sqsubseteq b`$, then $`x \lt \beta`$.
  - Sub1, $`\mu = |\gamma| + |\beta|`$: if $`\gamma = \psi_\Omega(c)`$, $`x \sqsubseteq c`$ and $`\gamma \lt \beta`$, then $`x \lt \beta`$.
  - Sub2, $`\mu = |\gamma| + |\beta|`$: if $`\gamma \lt w`$ and $`w \sqsubseteq b`$, then $`\gamma \lt \beta`$.
  - Tr, $`\mu = |\gamma| + |\beta| + |\alpha|`$: if $`\gamma \lt \beta \lt \alpha`$, then $`\gamma \lt \alpha`$.
- Tr has three main cases.
  - $`\gamma \lt \beta`$ by the second clause of 5(b): there is a $`w \sqsubseteq b`$ with $`\gamma \le w`$. Sub1 gives $`w \lt \alpha`$, and Tr gives $`\gamma \lt \alpha`$, since $`|w| \lt |\beta|`$.
  - $`\beta \lt \alpha`$ by the second clause: there is a $`w \sqsubseteq a`$ with $`\beta \le w`$. Tr gives $`\gamma \lt w`$, and Sub2 gives $`\gamma \lt \alpha`$.
  - Both by the first clause: $`K_\alpha(c) \subseteq K_\beta(c)`$ (by Tr for $`v \sqsubseteq c`$), and transitivity of the arithmetic layer.
- The structure of K (`Kset_reach`): if $`\psi_\Omega(y) \sqsubseteq c`$, then one of the following holds. Some ψ-term $`\psi_\Omega(z) \sqsubseteq c`$ below $`X`$ contains $`\psi_\Omega(y)`$ or is $`\psi_\Omega(y)`$. Or $`y \in K_X(c)`$ and $`K_X(y) \subseteq K_X(c)`$.

Findings:

- By CB, if $`\beta = \psi_\Omega(b) \in OT`$, then every ψ-subterm of $`b`$ is below $`\beta`$, so $`K_\beta(b) = \emptyset`$. On this fragment the condition $`K_\beta(b) \lt b`$ of Def 3.31 is equivalent to that.
- $`\psi_\Omega`$ is not monotone on $`OT(I_N)`$. For example $`\psi_\Omega(\Omega+2) \lt \Omega+1`$, but $`\psi_\Omega(\psi_\Omega(\Omega+2)) \gt \psi_\Omega(\Omega+1)`$ (all three terms are in $`OT(I_N)`$). So the comparison does not reduce to a lexicographic comparison of arguments, and the four lemmas above are needed.

To extend the proof to all of $`OT(I_N)`$, add $`I_N`$ and $`\psi_{I_N}`$, †-terms, $`\psi_\kappa^f`$ and the collapsed terms. CB, Sub1 and Sub2 are transitivity through the subterm relation, so each kind of subterm (the ψ-subscript $`\kappa`$, the base of a †, and so on) needs lemmas of the same form.
