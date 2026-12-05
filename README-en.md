[English](README-en.md) | [Japanese](README.md)

# oa-of-pi-n-collection-lean: formalizing the ordinal analysis of Π_N-Collection

This repository is for a Lean 4 formalization of Toshiyasu Arai's paper "An ordinal analysis of $`\Pi_N`$-Collection" ([arXiv:2311.12459](https://arxiv.org/abs/2311.12459), v4, 2025).

- Status: in progress. The first part of §3 ($`\tilde\theta_b(\xi;\Lambda)`$, finite functions, computing on terms in normal form) is proved. The order $`\lt`$ and $`OT(I_N)`$ are written as executable definitions. That the order satisfies the recursion of Def 3.35 is proved, and both are tested on small terms. Prop 3.36–3.41 and Lemmas 3.42.1, 3.43 are tested on small terms too. That $`\lt`$ is a linear order (Lemma 3.37) is proved on the terms of $`OT(I_N)`$ built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N} and S^{†j} (a fragment), on these terms extended by ψ_S with a †-term S as subscript and no finite function, and on these terms with a finite function {(d, ξ)} allowed on ψ_S; the general case is not proved yet. See [notes/00-paper-map-en.md](notes/00-paper-map-en.md).
- Goal: no `sorry` and no new axioms. The final theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main theorems of the paper

$`N`$ is a fixed positive integer. The notation is as follows.

- $`\Omega = \omega_1^{\mathrm{CK}}`$ is the least recursively regular ordinal.
- $`\psi_\Omega`$ is a collapsing function with $`\psi_\Omega(\alpha) \lt \Omega`$.
- $`I_N`$ is a term denoting an ordinal with $`L_{I_N} \models \mathrm{KP}\omega + \Pi_N\text{-Collection} + (V = L)`$.
- $`\mathrm{KP}\omega + \Pi_N`$-Collection is Kripke-Platek set theory with the axiom of infinity, plus the following axiom for each $`\Pi_N`$-formula $`A`$.

```math
\forall x \in a\, \exists y\, A(x, y) \to \exists b\, \forall x \in a\, \exists y \in b\, A(x, y)
```

- $`\mathrm{SI}_N`$ is a set theory extending $`\mathrm{KP}\omega + \Pi_N`$-Collection. Its language has predicates $`\mathrm{st}_i`$ ($`0 \lt i \le N`$) for $`i`$-stable sets (transitive non-empty sets $`M`$ with $`M \prec_{\Sigma_i} V`$).

Theorem 1.1 (upper bound). For a $`\Sigma_1`$-sentence $`\theta`$ in the language $`\{\in\}`$,

```math
\mathrm{SI}_N \vdash \theta^{L_\Omega} \implies L_{\psi_\Omega(\varepsilon_{I_N+1})} \models \theta
```

Theorem 1.2 (lower bound). For each $`\alpha \lt \psi_\Omega(\varepsilon_{I_N+1})`$,

```math
\Sigma^1_{N+2}\text{-DC} + \mathrm{BI} \vdash \mathrm{Wo}[\alpha]
```

Theorem 1.3.

```math
|\Delta^1_{N+2}\text{-CA}+\mathrm{BI}| = |\Sigma^1_{N+2}\text{-AC}+\mathrm{BI}| = |\Sigma^1_{N+2}\text{-DC}+\mathrm{BI}| = |\mathrm{KP}\omega+\Pi_N\text{-Collection}|_{\Sigma_1^\Omega} = \psi_\Omega(\varepsilon_{I_N+1})
```

Theorem 1.4.

```math
\psi_\Omega(I_\omega) := \sup\{\psi_\Omega(I_N) : 0 < N < \omega\} = |\mathrm{Z}_2| = |\mathrm{ZFC}-\mathrm{Power}|_{\Sigma_1^\Omega}
```

## Structure of the paper

| Section | Pages | Contents | Used for |
|---|---|---|---|
| §2 | 3–5 | Interprets the second-order arithmetic $`\Sigma^1_{N+2}`$-DC+BI in $`\mathrm{KP}\omega+\Pi_N`$-Collection+$`(V=L)`$. Shows that $`\mathrm{KP}\omega+\Pi_N`$-Collection is contained in $`\mathrm{SI}_N`$. | Connecting the theories in Theorem 1.3 |
| §3 | 6–29 | Defines the functions $`\tilde\theta_b(\xi;\Lambda)`$, finite functions, Skolem hulls, collapsing functions $`\psi`$ and Mahlo classes. Justifies them by assuming shrewd cardinals, and extracts a computable notation system $`OT(I_N)`$. | Basis of both directions |
| §4 | 30–57 | Operator controlled derivations (Buchholz's method). Embeds finite proofs into infinitary derivations, eliminates cuts and collapses. | Theorem 1.1 |
| §5 | 58–91 | Eliminates stable ordinals from derivations (capping, recapping, elimination of the inference (rfl)). | Theorem 1.1 |
| §6–7 | 92–119 | Proves the well-foundedness of $`OT(I_N)`$ with maximal distinguished sets. | Theorem 1.2 |
| §8 | 120–121 | Consequences for $`\mathrm{Z}_2`$ (conservativity, reflection principles, provably recursive functions). | Corollaries |

## Plan of the formalization

1. $`N`$ is a Lean parameter (`N : ℕ`, `0 < N`), because Theorem 1.4 uses every $`N`$.
2. The notation system $`OT(I_N)`$ is handled purely syntactically. Sections 3.1–3.3 of the paper justify the definitions by assuming that the $`N`$-shrewd cardinals are stationary below a regular cardinal $`I_N`$. Lean's type theory is equiconsistent with ZFC plus "there are $`n`$ inaccessible cardinals" for each $`n`$. Shrewd cardinals are weakly compact, so this assumption is stronger and cannot be proved in Lean. We add no new axioms, so we do not use the assumption. Instead, the properties of the order are proved directly on terms.
3. The first milestone is the well-foundedness of $`OT(I_N)`$ (the content of Theorem 1.2): the order $`\lt`$ on $`\{\alpha \in OT(I_N) : \alpha \lt \Omega\}`$ is well-founded, proved in Lean along the argument of §6–7. Comprehension is unrestricted in Lean's logic, so the claim "provable in $`\Sigma^1_{N+2}`$-DC+BI" is not formalized at this stage.
4. The second milestone is Theorem 1.1: the syntax and proof system of $`\mathrm{SI}_N`$, RS-terms, operator controlled derivations, and the elimination of stable ordinals.
5. Provability inside second-order arithmetic (Theorem 1.2 as stated) and §8 come last.

### Hard parts

- Lemma 3.37 (the order $`\lt`$ on $`OT(I_N)`$ is a computable linear order) has no written proof in the paper. The definition of the order (Definition 3.35) is designed to match the intended interpretation over large cardinals, and transitivity and trichotomy are read off from that interpretation. Under plan item 2, they must be proved on terms from scratch. On the fragment with ψ_Ω, ψ_{I_N} and † this is done: three lemmas on transitivity through subterms and transitivity itself are proved together, by induction on a measure built from the lengths of the terms. On the level of I_N, the order of †-terms is lexicographic in the base and the sequence of †s (section 7 of [notes/00-paper-map-en.md](notes/00-paper-map-en.md)). It is also done on the fragment extended by ψ_S with a †-term S as subscript and no finite function. The atoms on the level of I_N get keys made of a root and a list of steps. That the order is the lexicographic order of keys is proved together with linearity, by induction on length (section 8 of the same file). It is also done on the fragment with a finite function {(d, ξ)} allowed on ψ_S. ψ-terms with a common subscript and a common argument are ordered lexicographically by their finite functions (section 9 of the same file).
- The definition of $`OT(I_N)`$ (Definition 3.31) defines simultaneously the set of terms, the order, $`K_X(\alpha)`$, $`M_\rho`$ and the Mostowski collapse $`\alpha[\rho/S]`$. In Lean it is written by well-founded recursion on the length of terms.
- §4–5 take 62 of the paper's 123 pages.

## Progress

[notes/00-paper-map-en.md](notes/00-paper-map-en.md) maps the paper's numbers to Lean names and lists what is done and the corrections to the paper.

## Tools

The Lean 4 language can express what this formalization needs: infinitely branching inductive types, derivations whose heights are ordinals, well-founded recursion and classical logic. What is missing is library support. The result of a survey made in December 2026 is as follows.

| Needed | Mathlib | Foundation | This repository |
|---|---|---|---|
| Ordinals, Cantor normal form, Veblen function, $`\varepsilon`$, $`\Gamma`$ | yes (`Ordinal.CNF`, `Ordinal.veblen`, `Ordinal.epsilon`, `Ordinal.gamma`) | | |
| Club sets, stationary sets, regular cardinals | yes (`IsClub`, `IsStationary`, `Cardinal.IsRegular`) | | |
| Primitive recursive and computable functions | yes (`Primrec`, `Computable`) | | |
| $`V_\alpha`$ | yes (`ZFSet.vonNeumann`) | | |
| Syntax and semantics of first-order logic | yes (`ModelTheory`; no proof system) | yes (LK, cut elimination, completeness theorem) | |
| Lévy hierarchy $`\Sigma_n`$ of set-theoretic formulas | no | yes | |
| Second-order arithmetic | no | axioms of $`\mathrm{Z}_2`$ and $`\mathrm{ACA}_0`$, and LK | build $`\Sigma^1_{N+2}`$-DC+BI |
| KP, admissible sets, constructible universe $`L`$ | no | no | build |
| Shrewd cardinals, subtle cardinals | no | no | not used (plan item 2) |
| $`\tilde\theta_b(\xi;\Lambda)`$, finite functions, notation system $`OT(I_N)`$ | no | no | build |
| RS-terms, operator controlled derivations, derivations with caps | no | no | build |
| Distinguished sets | no | no | build |

- Stages 1 and 2 (§3, §6–7) need only Mathlib.
- Whether to use Foundation is decided at stage 3 (§2, §4–5). The master branch of Foundation requires Lean 4.36.0, a different version from Mathlib v4.33.1 used in the other repositories.
- Prior work: [MaxWellApexLab/OrdinalAnalysis](https://github.com/MaxWellApexLab/OrdinalAnalysis) formalizes in Lean 4, on top of Foundation, the ordinal analyses of PA, ACA, $`\mathrm{ID}_1`$, $`\mathrm{ID}_n`$ and $`\mathrm{ID}_\omega`$ (according to its README; we have not built it). It contains Buchholz's operator controlled derivations and collapsing theorem, so it is a reference for the design. It states no license, so no code is copied from it.
- We found no Lean formalization dealing with stable ordinals or $`\Pi_N`$-Collection.

## Directory layout

```
oa-of-pi-n-collection-lean/
├── README.md, README-en.md  overview, plan, references
├── lakefile.toml, lean-toolchain
├── PiNColl.lean             root of the library; imports every module
├── PiNColl/
│   ├── Audit.lean           #print axioms of the proved theorems
│   ├── Statement.lean       only the statements of the final theorems (the place to read and check the definitions)
│   ├── Theta/               start of §3: θ̃_b(ξ;Λ), normal forms to base Λ, SC_Λ, finite functions, f <^c_Λ ξ, irreducibility
│   ├── Notation/            §3.4–3.5: the notation system OT(I_N)
│   │   ├── Term.lean        syntax and length of terms, values of terms for given values of atoms
│   │   ├── Arith.lean       the comparison cmpA of normal forms built by + and φ (§3.4)
│   │   ├── ArithOrder.lean  cmpA is a linear order when the order on atoms is
│   │   ├── Syntax.lean      ≺, α^{†i⃗}, the levels of SSt_i and LSt_i, SC (Definitions 3.28, 3.29, Proposition 3.32)
│   │   ├── Ops.lean         +, φ, Λ^ξ, θ̃_b(ξ;Λ) on terms (Definition 3.1)
│   │   ├── BaseOps.lean     log_Λ, hd, tl, segments on terms (Definition 3.2)
│   │   ├── FinOps.lean      f <^c_Λ ξ on terms (Definition 3.4)
│   │   ├── Congr.lean       the computations on terms look only at comparisons of the atoms of their arguments
│   │   ├── Order.lean       K_X(α), f <^b_lx g, the order < (Definitions 3.25, 3.33–3.35), executable
│   │   ├── OrderUnfold.lean < satisfies the recursion of Definition 3.35
│   │   ├── OT.lean          OT(I_N), p_0(α), M_α, the collapse α[ρ/S] (Definitions 3.24, 3.30, 3.31, 3.33)
│   │   ├── Linear.lean      first properties of the order of atoms (irreflexive, I_N largest, ψ_κ^f(a) < κ)
│   │   ├── LinearDag.lean   < is a strict linear order on the fragment with ψ_Ω, ψ_{I_N} and † (part of Lemma 3.37)
│   │   ├── PsiS/            < is a strict linear order on that fragment extended by ψ_S with a †-term S as subscript (part of Lemma 3.37)
│   │   ├── PsiF/            < is a strict linear order on that fragment with a finite function {(d, ξ)} allowed on ψ_S (part of Lemma 3.37)
│   │   ├── Hull.lean        (planned) Skolem hulls on terms and H_γ[Θ] (Definitions 3.46–3.50)
│   │   └── Trail.lean       (planned) the rest of §3.5
│   ├── WellFounded/         §6–7: well-foundedness
│   │   ├── Props.lean       §6.2
│   │   ├── Coefficients.lean  §6.3
│   │   ├── Distinguished.lean §7.1
│   │   ├── GX.lean          §7.2
│   │   ├── Layers.lean      §7.3
│   │   └── Main.lean        well-foundedness of < on OT(I_N) ∩ Ω
│   ├── Theory/              §2: formal theories
│   │   ├── Syntax.lean      the language {∈, M_0, st_i} and Δ_0, Σ_n, Π_n
│   │   ├── KP.lean          KPω and Π_N-Collection
│   │   ├── SIN.lean         SI_N, Lemmas 2.4, 2.5
│   │   └── SecondOrder.lean Σ^1_{N+2}-DC+BI and its interpretation in set theory (Lemma 2.3)
│   ├── RS/                  §4.1: RS-terms, RS-formulas, rk
│   ├── Derivation/          §4.3–4.4: operator controlled derivations, derivations with caps
│   ├── Elimination/         §5: elimination of stable ordinals and Theorem 1.1
│   └── Semantics/           optional: the intended interpretation with large cardinals as a hypothesis (to cross-check definitions)
├── test/                    computing the order and Props 3.36–3.43 on small terms
├── notes/                   design notes (paper numbers to Lean names, progress, typos in the paper)
└── study/                   background for readers (optional)
```

- The files marked (planned), Statement.lean, the directories from WellFounded/ on, and study/ do not exist yet. `PiNColl/Audit.lean` lists `#print axioms` of the proved theorems.
- Dependencies go Theta → Notation → WellFounded, Notation → RS → Derivation → Elimination, and Theory → Derivation.
- Definitions in `Notation/` that depend on each other (OT(I_N), the order and $`K_X`$) may be put in one file.

## References

- T. Arai, "An ordinal analysis of $`\Pi_N`$-Collection", [arXiv:2311.12459](https://arxiv.org/abs/2311.12459), v4, 2025. The paper formalized here.
- T. Arai, "An ordinal analysis of $`\Pi_1`$-Collection", [arXiv:2112.09871v10](https://arxiv.org/abs/2112.09871v10), 2023. The case $`N = 1`$. It was withdrawn in v11 and its content is contained in the target paper. v10 is still available.
- T. Arai, "An ordinal analysis of a single stable ordinal", [arXiv:2208.12944](https://arxiv.org/abs/2208.12944). Reference [5] of the target paper.
- T. Arai, "Wellfoundedness proof with the maximal distinguished set", Arch. Math. Logic 62 (2023) 333–357, [arXiv:2211.08619](https://arxiv.org/abs/2211.08619). Reference [4] of the target paper.
- T. Arai, "A simplified ordinal analysis of first-order reflection", J. Symb. Logic 85 (2020) 1163–1185, [arXiv:1907.07611](https://arxiv.org/abs/1907.07611). Reference [2] of the target paper.
- T. Arai, "Quick cut-elimination for strictly positive cuts", Ann. Pure Appl. Logic 162 (2011) 807–815, [arXiv:1010.4111](https://arxiv.org/abs/1010.4111). Reference [1] of the target paper (used in §8).
- T. Arai, *Ordinal Analysis with an Introduction to Proof Theory*, Springer, 2020.
- W. Buchholz, "Normalfunktionen und konstruktive Systeme von Ordinalzahlen", in: Proof Theory Symposion Kiel 1974, Lect. Notes Math. 500, Springer, 1975, 4–25. Source of distinguished sets.
- W. Buchholz, "A new system of proof-theoretic ordinal functions", Ann. Pure Appl. Logic 32 (1986) 195–207, [LMU ePub](https://epub.ub.uni-muenchen.de/3841/). Source of the $`\psi`$-functions.
- W. Buchholz, "A simplified version of local predicativity", in: Proof Theory, Cambridge UP, 1992, 115–147, [LMU ePub](https://epub.ub.uni-muenchen.de/3847/). Source of operator controlled derivations.
- M. Rathjen, "Proof theory of reflection", Ann. Pure Appl. Logic 68 (1994) 181–224, [doi:10.1016/0168-0072(94)90074-4](https://doi.org/10.1016/0168-0072(94)90074-4).
- M. Rathjen, "An ordinal analysis of parameter free $`\Pi^1_2`$-comprehension", Arch. Math. Logic 44 (2005) 263–362. Source of shrewd cardinals.
- J. Barwise, *Admissible Sets and Structures*, Springer, 1975. Freely available on Project Euclid as Perspectives in Logic Vol. 7. Used in Lemma 2.1 (Chapter I) and for <_L (Chapter V).
- G. Jäger, *Theories for Admissible Sets: A Unifying Approach to Proof Theory*, Bibliopolis, 1986. Used in Lemma 2.2.
- S. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge UP, 2009.

### Lean libraries and prior work

- [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4)
- [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation): formalization of first-order logic, arithmetic, set theory and second-order arithmetic. Apache-2.0.
- [MaxWellApexLab/OrdinalAnalysis](https://github.com/MaxWellApexLab/OrdinalAnalysis): Lean 4 formalization of ordinal analyses from PA up to $`\mathrm{ID}_\omega`$.
- [FormalizedFormalLogic/goodstein-independence](https://github.com/FormalizedFormalLogic/goodstein-independence): formalization of the Kirby–Paris theorem, including cut elimination with ordinal bounds. Apache-2.0.
