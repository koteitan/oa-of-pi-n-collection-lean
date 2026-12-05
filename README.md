[English](README-en.md) | [Japanese](README.md)

# oa-of-pi-n-collection-lean：Π_N-Collection の順序数解析の形式化

新井敏康氏の論文 "An ordinal analysis of $`\Pi_N`$-Collection"（[arXiv:2311.12459](https://arxiv.org/abs/2311.12459)、v4、2025 年）を Lean 4 で形式化するためのリポジトリである。

- 状態：作業中である。§3 の前半（$`\tilde\theta_b(\xi;\Lambda)`$、有限関数、正規形の項の上の計算）は証明済みである。順序 $`\lt`$ と $`OT(I_N)`$ は実行できる定義として書いた。順序が Def 3.35 の再帰式を満たすことは証明済みで、両方とも小さい項で試験した。Prop 3.36–3.41 と Lemma 3.42.1、3.43 も小さい項で試験した。$`\lt`$ が線形順序であること（Lemma 3.37）は、0、Ω、I_N、+、φ、ψ_Ω、ψ_{I_N}、S^{†j} で作る $`OT(I_N)`$ の項（断片）と、それに †の項 S を添字とする ψ_S（有限関数なし）を加えた項、さらに ψ_S に有限関数 {(d, ξ)} を許した項の上で証明した。一般の場合の証明はまだ無い。詳細は [notes/00-paper-map.md](notes/00-paper-map.md) にある。
- 目標：`sorry` を使わず、新しい公理も足さない。最終定理の公理は `propext`、`Classical.choice`、`Quot.sound` だけにする。

## 論文の主定理

$`N`$ は正の整数を一つ固定したものである。記号は次のとおりである。

- $`\Omega = \omega_1^{\mathrm{CK}}`$ は最小の再帰的正則順序数である。
- $`\psi_\Omega`$ は $`\psi_\Omega(\alpha) \lt \Omega`$ となる崩壊関数である。
- $`I_N`$ は $`L_{I_N} \models \mathrm{KP}\omega + \Pi_N\text{-Collection} + (V = L)`$ となる順序数を表す項である。
- $`\mathrm{KP}\omega + \Pi_N`$-Collection は、無限公理つきの Kripke-Platek 集合論に、$`\Pi_N`$ 論理式 $`A`$ についての次の公理を足した理論である。

```math
\forall x \in a\, \exists y\, A(x, y) \to \exists b\, \forall x \in a\, \exists y \in b\, A(x, y)
```

- $`\mathrm{SI}_N`$ は $`\mathrm{KP}\omega + \Pi_N`$-Collection を拡張した集合論である。言語に、$`i`$-安定な集合（$`M \prec_{\Sigma_i} V`$ となる、推移的で空でない集合 $`M`$）を表す述語 $`\mathrm{st}_i`$（$`0 \lt i \le N`$）を持つ。

定理 1.1（上界）。$`\theta`$ が言語 $`\{\in\}`$ の $`\Sigma_1`$ 文のとき、

```math
\mathrm{SI}_N \vdash \theta^{L_\Omega} \implies L_{\psi_\Omega(\varepsilon_{I_N+1})} \models \theta
```

定理 1.2（下界）。各 $`\alpha \lt \psi_\Omega(\varepsilon_{I_N+1})`$ について、

```math
\Sigma^1_{N+2}\text{-DC} + \mathrm{BI} \vdash \mathrm{Wo}[\alpha]
```

定理 1.3。

```math
|\Delta^1_{N+2}\text{-CA}+\mathrm{BI}| = |\Sigma^1_{N+2}\text{-AC}+\mathrm{BI}| = |\Sigma^1_{N+2}\text{-DC}+\mathrm{BI}| = |\mathrm{KP}\omega+\Pi_N\text{-Collection}|_{\Sigma_1^\Omega} = \psi_\Omega(\varepsilon_{I_N+1})
```

定理 1.4。

```math
\psi_\Omega(I_\omega) := \sup\{\psi_\Omega(I_N) : 0 < N < \omega\} = |\mathrm{Z}_2| = |\mathrm{ZFC}-\mathrm{Power}|_{\Sigma_1^\Omega}
```

## 論文の構成

| 節 | ページ | 内容 | 使い道 |
|---|---|---|---|
| §2 | 3–5 | 二階算術 $`\Sigma^1_{N+2}`$-DC+BI を $`\mathrm{KP}\omega+\Pi_N`$-Collection+$`(V=L)`$ に解釈する。$`\mathrm{KP}\omega+\Pi_N`$-Collection が $`\mathrm{SI}_N`$ に含まれることを示す。 | 定理 1.3 で理論をつなぐ |
| §3 | 6–29 | 関数 $`\tilde\theta_b(\xi;\Lambda)`$、有限関数、Skolem 包、崩壊関数 $`\psi`$、Mahlo 類を定義する。shrewd 基数の存在を仮定してこれらを正当化し、計算可能な表記系 $`OT(I_N)`$ を取り出す。 | 両方の向きの土台 |
| §4 | 30–57 | 作用素制御導出（Buchholz の方法）。有限の証明を無限の導出に埋め込み、カットを除き、崩壊させる。 | 定理 1.1 |
| §5 | 58–91 | 導出から安定順序数を除く（capping、recapping、推論 (rfl) の除去）。 | 定理 1.1 |
| §6–7 | 92–119 | 極大 distinguished 集合を使って $`OT(I_N)`$ の整礎性を証明する。 | 定理 1.2 |
| §8 | 120–121 | $`\mathrm{Z}_2`$ についての帰結（保存拡大性、反映原理、証明可能再帰関数）。 | 系 |

## 形式化の方針

1. $`N`$ は Lean の引数にする（`N : ℕ`、`0 < N`）。定理 1.4 がすべての $`N`$ を使うからである。
2. 表記系 $`OT(I_N)`$ は構文だけで扱う。論文の §3.1–3.3 は、正則基数 $`I_N`$ の下で $`N`$-shrewd 基数の集合が stationary であることを仮定して、定義を正当化する。Lean の型理論は、ZFC に「到達不能基数が $`n`$ 個ある」を各 $`n`$ について足した理論と無矛盾性の強さが同じである。shrewd 基数は弱コンパクト基数でもあり、この仮定はそれより強いので、Lean の中では証明できない。新しい公理も足さないので、この仮定は使わない。代わりに、順序の性質を項の上で直接証明する。
3. 最初の到達点は $`OT(I_N)`$ の整礎性（定理 1.2 の中身）である。$`\{\alpha \in OT(I_N) : \alpha \lt \Omega\}`$ の上の $`\lt`$ が整礎であることを、§6–7 の議論に沿って Lean の中で証明する。Lean の論理では集合の内包に制限が無い。そのため「$`\Sigma^1_{N+2}`$-DC+BI で証明できる」という部分は、この段階では形式化しない。
4. 次の到達点は定理 1.1 である。$`\mathrm{SI}_N`$ の構文と証明系、RS 項、作用素制御導出、安定順序数の除去を作る。
5. 二階算術の中での証明可能性（定理 1.2 そのもの）と §8 は最後に回す。

### 難所

- 補題 3.37（$`OT(I_N)`$ の $`\lt`$ は計算可能な線形順序である）には、論文に証明が書かれていない。順序の定義（定義 3.35）は、大基数の上の意図した解釈に合うように作られている。推移性と三分律は、その解釈から読み取られている。方針 2 を取ると、これを項の上で新しく証明する必要がある。ψ_Ω、ψ_{I_N}、† の断片の上では、部分項を通した推移律の補題 3 つと推移律を、項の長さの測度の帰納法で同時に示して証明した。I_N の階層では、†の項の順序は底と †の列についての辞書式順序になる（[notes/00-paper-map.md](notes/00-paper-map.md) の 7）。†の項を添字とする ψ_S（有限関数なし）を加えた断片の上でも証明した。I_N の階層の原子に、根と段の列からなるキーを割り当てる。順序がキーの辞書式順序と一致することを、線形性と同時に長さの帰納法で示した（同じファイルの 8）。さらに ψ_S に有限関数 {(d, ξ)} を許した断片の上でも証明した。添字と引数が同じ ψ 項は、有限関数の辞書式順序で並ぶ（同じファイルの 9）。
- $`OT(I_N)`$ の定義（定義 3.31）は、項の集合、順序、$`K_X(\alpha)`$、$`M_\rho`$、Mostowski 崩壊 $`\alpha[\rho/S]`$ を同時に定める。Lean では項の長さについての整礎再帰で書く。
- §4–5 は論文 123 ページのうち 62 ページを占める。

## 進み具合

論文の番号と Lean の名前の対応、済んだ部分、論文の修正点は [notes/00-paper-map.md](notes/00-paper-map.md) にまとめた。

## 道具

Lean 4 の言語は、この形式化に要るものを書ける。無限に分岐する帰納型、順序数で高さを測る導出、整礎再帰、古典論理である。足りないのはライブラリである。2026 年 12 月時点で調べた結果は次のとおりである。

| 要るもの | Mathlib | Foundation | このリポジトリ |
|---|---|---|---|
| 順序数、Cantor 標準形、Veblen 関数、$`\varepsilon`$、$`\Gamma`$ | ある（`Ordinal.CNF`、`Ordinal.veblen`、`Ordinal.epsilon`、`Ordinal.gamma`） | | |
| club 集合、stationary 集合、正則基数 | ある（`IsClub`、`IsStationary`、`Cardinal.IsRegular`） | | |
| 原始再帰関数、計算可能関数 | ある（`Primrec`、`Computable`） | | |
| $`V_\alpha`$ | ある（`ZFSet.vonNeumann`） | | |
| 一階述語論理の構文と意味論 | ある（`ModelTheory`。証明系は無い） | ある（LK、カット除去、完全性定理） | |
| 集合論の論理式の Lévy 階層 $`\Sigma_n`$ | 無い | ある | |
| 二階算術 | 無い | $`\mathrm{Z}_2`$、$`\mathrm{ACA}_0`$ の公理と LK | $`\Sigma^1_{N+2}`$-DC+BI を作る |
| KP、許容集合、構成的宇宙 $`L`$ | 無い | 無い | 作る |
| shrewd 基数、subtle 基数 | 無い | 無い | 使わない（方針 2） |
| $`\tilde\theta_b(\xi;\Lambda)`$、有限関数、表記系 $`OT(I_N)`$ | 無い | 無い | 作る |
| RS 項、作用素制御導出、cap 付き導出 | 無い | 無い | 作る |
| distinguished 集合 | 無い | 無い | 作る |

- 段階 1・2（§3、§6–7）は Mathlib だけで進められる。
- Foundation を使うかは段階 3（§2、§4–5）で決める。Foundation の master は Lean 4.36.0 を要求し、他のリポジトリで使っている Mathlib v4.33.1 と版が違うからである。
- 先行研究：[MaxWellApexLab/OrdinalAnalysis](https://github.com/MaxWellApexLab/OrdinalAnalysis) は、Foundation の上で PA、ACA、$`\mathrm{ID}_1`$、$`\mathrm{ID}_n`$、$`\mathrm{ID}_\omega`$ の順序数解析を Lean 4 で行っている（README による。ビルドは確かめていない）。Buchholz の作用素制御導出と崩壊定理を含むので、設計の参考にする。ライセンスの記載が無いので、コードは写さない。
- 安定順序数や $`\Pi_N`$-Collection を扱う Lean の形式化は見つからなかった。

## ディレクトリ構成

```
oa-of-pi-n-collection-lean/
├── README.md, README-en.md  概要、方針、参考文献
├── lakefile.toml, lean-toolchain
├── PiNColl.lean             ライブラリの根。全モジュールを import する
├── PiNColl/
│   ├── Audit.lean           証明した定理の #print axioms
│   ├── Statement.lean       最終定理の文だけを置く（定義が正しいかを読んで確かめる場所）
│   ├── Theta/               §3 冒頭：θ̃_b(ξ;Λ)、底 Λ の標準形、SC_Λ、有限関数、f <^c_Λ ξ、既約性
│   ├── Notation/            §3.4–3.5：表記系 OT(I_N)
│   │   ├── Term.lean        項の構文、長さ、原子に値を与えたときの項の値
│   │   ├── Arith.lean       + と φ でできた正規形の比較 cmpA（§3.4）
│   │   ├── ArithOrder.lean  原子の線形順序から cmpA が線形順序になること
│   │   ├── Syntax.lean      ≺、α^{†i⃗}、SSt_i と LSt_i の水準、SC（定義 3.28、3.29、命題 3.32）
│   │   ├── Ops.lean         項の上の +、φ、Λ^ξ、θ̃_b(ξ;Λ)（定義 3.1）
│   │   ├── BaseOps.lean     項の上の log_Λ、hd、tl、切片（定義 3.2）
│   │   ├── FinOps.lean      項の上の f <^c_Λ ξ（定義 3.4）
│   │   ├── Congr.lean       項の上の計算が、引数の原子の比較しか見ないこと
│   │   ├── Order.lean       K_X(α)、f <^b_lx g、順序 <（定義 3.25、3.33–3.35）、実行できる定義
│   │   ├── OrderUnfold.lean < が定義 3.35 の再帰式を満たすこと
│   │   ├── OT.lean          OT(I_N)、p_0(α)、M_α、崩壊 α[ρ/S]（定義 3.24、3.30、3.31、3.33）
│   │   ├── Linear.lean      原子の順序の最初の性質（非反射律、I_N が最大、ψ_κ^f(a) < κ）
│   │   ├── LinearDag.lean   ψ_Ω、ψ_{I_N}、† の断片の上で < が狭義の線形順序であること（補題 3.37 の一部）
│   │   ├── PsiS/            さらに †の項を添字とする ψ_S を加えた断片の上で < が狭義の線形順序であること（補題 3.37 の一部）
│   │   ├── PsiF/            さらに ψ_S に有限関数 {(d, ξ)} を許した断片の上で < が狭義の線形順序であること（補題 3.37 の一部）
│   │   ├── Hull.lean        （予定）項の上の Skolem 包と H_γ[Θ]（定義 3.46–3.50）
│   │   └── Trail.lean       （予定）§3.5 の残り
│   ├── WellFounded/         §6–7：整礎性
│   │   ├── Props.lean       §6.2
│   │   ├── Coefficients.lean  §6.3
│   │   ├── Distinguished.lean §7.1
│   │   ├── GX.lean          §7.2
│   │   ├── Layers.lean      §7.3
│   │   └── Main.lean        OT(I_N) ∩ Ω の上の < の整礎性
│   ├── Theory/              §2：形式理論
│   │   ├── Syntax.lean      言語 {∈, M_0, st_i} と Δ_0、Σ_n、Π_n
│   │   ├── KP.lean          KPω と Π_N-Collection
│   │   ├── SIN.lean         SI_N、補題 2.4、2.5
│   │   └── SecondOrder.lean Σ^1_{N+2}-DC+BI と集合論への解釈（補題 2.3）
│   ├── RS/                  §4.1：RS 項、RS 論理式、rk
│   ├── Derivation/          §4.3–4.4：作用素制御導出、cap 付き導出
│   ├── Elimination/         §5：安定順序数の除去と定理 1.1
│   └── Semantics/           任意：大基数を仮定に置いた意図した解釈（定義の検算用）
├── test/                    小さな項で順序と命題 3.36–3.43 を計算して確かめる
├── notes/                   設計メモ（論文の番号と Lean の名前の対応表、進み具合、論文の誤植）
└── study/                   読むための解説（任意）
```

- （予定）と書いたファイルと、Statement.lean、WellFounded/ から下のディレクトリと study/ はまだ無い。`PiNColl/Audit.lean` は証明した定理の `#print axioms` を並べる。
- 依存の向きは Theta → Notation → WellFounded、Notation → RS → Derivation → Elimination、Theory → Derivation である。
- `Notation/` の定義のうち互いに依存するもの（OT(I_N) と順序と $`K_X`$）は、一つのファイルにまとめることがある。

## 参考文献

- T. Arai, "An ordinal analysis of $`\Pi_N`$-Collection", [arXiv:2311.12459](https://arxiv.org/abs/2311.12459), v4, 2025. 形式化の対象である。
- T. Arai, "An ordinal analysis of $`\Pi_1`$-Collection", [arXiv:2112.09871v10](https://arxiv.org/abs/2112.09871v10), 2023. $`N = 1`$ の場合を扱う論文である。v11 で撤回され、内容は対象論文に含まれた。v10 は今も読める。
- T. Arai, "An ordinal analysis of a single stable ordinal", [arXiv:2208.12944](https://arxiv.org/abs/2208.12944). 対象論文の文献 [5] である。
- T. Arai, "Wellfoundedness proof with the maximal distinguished set", Arch. Math. Logic 62 (2023) 333–357, [arXiv:2211.08619](https://arxiv.org/abs/2211.08619). 対象論文の文献 [4] である。
- T. Arai, "A simplified ordinal analysis of first-order reflection", J. Symb. Logic 85 (2020) 1163–1185, [arXiv:1907.07611](https://arxiv.org/abs/1907.07611). 対象論文の文献 [2] である。
- T. Arai, "Quick cut-elimination for strictly positive cuts", Ann. Pure Appl. Logic 162 (2011) 807–815, [arXiv:1010.4111](https://arxiv.org/abs/1010.4111). 対象論文の文献 [1] である（§8 で使う）。
- T. Arai, *Ordinal Analysis with an Introduction to Proof Theory*, Springer, 2020.
- W. Buchholz, "Normalfunktionen und konstruktive Systeme von Ordinalzahlen", in: Proof Theory Symposion Kiel 1974, Lect. Notes Math. 500, Springer, 1975, 4–25. distinguished 集合の出典である。
- W. Buchholz, "A new system of proof-theoretic ordinal functions", Ann. Pure Appl. Logic 32 (1986) 195–207, [LMU ePub](https://epub.ub.uni-muenchen.de/3841/). $`\psi`$ 関数の出典である。
- W. Buchholz, "A simplified version of local predicativity", in: Proof Theory, Cambridge UP, 1992, 115–147, [LMU ePub](https://epub.ub.uni-muenchen.de/3847/). 作用素制御導出の出典である。
- M. Rathjen, "Proof theory of reflection", Ann. Pure Appl. Logic 68 (1994) 181–224, [doi:10.1016/0168-0072(94)90074-4](https://doi.org/10.1016/0168-0072(94)90074-4).
- M. Rathjen, "An ordinal analysis of parameter free $`\Pi^1_2`$-comprehension", Arch. Math. Logic 44 (2005) 263–362. shrewd 基数の出典である。
- J. Barwise, *Admissible Sets and Structures*, Springer, 1975. Project Euclid の Perspectives in Logic Vol. 7 で無料公開されている。補題 2.1（Chapter I）と <_L（Chapter V）で使う。
- G. Jäger, *Theories for Admissible Sets: A Unifying Approach to Proof Theory*, Bibliopolis, 1986. 補題 2.2 で使う。
- S. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge UP, 2009.

### Lean のライブラリと先行研究

- [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4)
- [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation)：一階述語論理、算術、集合論、二階算術の形式化。Apache-2.0。
- [MaxWellApexLab/OrdinalAnalysis](https://github.com/MaxWellApexLab/OrdinalAnalysis)：PA から $`\mathrm{ID}_\omega`$ までの順序数解析の Lean 4 による形式化。
- [FormalizedFormalLogic/goodstein-independence](https://github.com/FormalizedFormalLogic/goodstein-independence)：Kirby–Paris の定理の形式化。順序数の高さつきのカット除去を含む。Apache-2.0。
