import PiNColl.Notation.Linear
import PiNColl.Notation.OT

/-!
# Lemma 3.37 on the fragment with ψ_Ω, ψ_{I_N} and †

The fragment consists of the terms built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N} and S^{†j}. Here
S^{†j} needs 0 < j ≤ N for S = 0 and S = ψ_{I_N}(a), and 0 < j ≤ i for S = T^{†i}
(Definition 3.31.8). `Term.Frag N x` states that x is such a term and satisfies the conditions
of Definition 3.31 that concern it: the normal form conditions and K_α(a) < a for α = ψ_σ(a).
On this fragment the order of Definition 3.35 uses only the cases 1, 2, 3, 5(a) and 5(b). The
atoms are ordered by level,

  ψ_Ω(b) < Ω < {ψ_{I_N}(a), S^{†j}} < I_N,

and for the same subscript σ, with β = ψ_σ(b) and α = ψ_σ(a),

  β < α ⇔ (b < a ∧ K_α(b) < a) ∨ (a < b ∧ b ≤ K_β(a)).

On the level of I_N, every atom is x = B^{†⃗i} with B = 0 or B = ψ_{I_N}(b) and a sequence ⃗i
(`Term.dagBase`, `Term.dagSeq`; ⃗i is empty for x = B). Cases 2 and 3 give (`Term.ltAtom_L2`)

  B^{†⃗i} < C^{†⃗k} ⇔ B < C ∨ (B = C ∧ ⃗i <_lex ⃗k),

where <_lex is the lexicographic order of sequences, with a proper initial segment below the
longer sequence. The proof uses that the sequences are non-increasing.

This file proves that < is a strict linear order on the atoms of the fragment.

The proof is by induction on the largest length n. Trichotomy and asymmetry at length n need
linearity below n only. Transitivity at length n is proved together with three lemmas, by
induction on a measure μ. Here γ = ψ_σ(c), β = ψ_σ(b), α = ψ_σ(a) have the same subscript σ,
|x| is the length of x, and "x ⊑_σ c" means that x occurs in c through +, φ, the arguments of
ψ_τ with τ ≥ σ, and the bases of †-terms (`Term.OccT`).

* CB(x, β), μ = 2|β|: x = ψ_σ(y) ⊑_σ b ⇒ x < β;
* Sub1(x, γ, β), μ = |γ| + |β|: x = ψ_σ(y) ⊑_σ c and γ < β ⇒ x < β;
* Sub2(γ, w, β), μ = |γ| + |β|: γ < w = ψ_σ(z) and w ⊑_σ b ⇒ γ < β;
* Tr(γ, β, α), μ = |γ| + |β| + |α|: γ < β < α ⇒ γ < α.

Each of them uses the others only with a smaller μ. Transitivity for three atoms on the level
of I_N, one of them a †-term, follows from the formula above and transitivity for their bases,
which have a smaller μ.

When γ < β holds by the second clause, c ≤ t for some t ∈ K_γ(b). The ψ-term ψ_τ(t) ⊑ b may have the
higher subscript τ = I_N > σ = Ω. Then the proof does not use ψ_τ(t), but the first ψ-term with
subscript σ on the way from b to ψ_τ(t) (`Term.LinLe.w2`). Such a term exists: if there is none,
then t ∈ K_β(b) < b < c ≤ t. K_X passes through a †-term S^{†j} that is not below X into S. Since
S^{†j} < ψ_{I_N}(c) iff S < ψ_{I_N}(c), the base of a †-term below X = ψ_{I_N}(c) is below X as well
(`Term.reach_below`).
-/

namespace PiNColl

namespace Term

/-! ### The order of †-sequences -/

/-- The order of †-sequences: lexicographic, with a proper initial segment below the longer
sequence. -/
local notation:50 p " ≺ₗ " q => List.Lex (fun x y : ℕ ↦ x < y) p q

section Seq

theorem seqLt_irrefl : ∀ p : List ℕ, ¬ (p ≺ₗ p)
  | [], h => List.not_lex_nil h
  | v :: p, h => by
    rw [List.cons_lex_cons_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl v h
    · exact seqLt_irrefl p h

theorem seqLt_trans : ∀ {p q r : List ℕ}, (p ≺ₗ q) → (q ≺ₗ r) → (p ≺ₗ r)
  | _, _, [], _, h => absurd h List.not_lex_nil
  | [], _, _ :: _, _, _ => .nil
  | _ :: _, [], _, h, _ => absurd h List.not_lex_nil
  | u :: p, v :: q, w :: r, h1, h2 => by
    rw [List.cons_lex_cons_iff] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, seqLt_trans h1 h2⟩

theorem seqLt_tri : ∀ {p q : List ℕ}, p ≠ q → (p ≺ₗ q) ∨ (q ≺ₗ p)
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Or.inl .nil
  | _ :: _, [], _ => Or.inr .nil
  | u :: p, v :: q, h => by
    rw [List.cons_lex_cons_iff, List.cons_lex_cons_iff]
    rcases lt_trichotomy u v with huv | rfl | huv
    · exact Or.inl (Or.inl huv)
    · have : p ≠ q := fun e ↦ h (e ▸ rfl)
      rcases seqLt_tri this with h' | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · exact Or.inr (Or.inr ⟨rfl, h'⟩)
    · exact Or.inr (Or.inl huv)

theorem seqLt_asymm {p q : List ℕ} (h1 : p ≺ₗ q) (h2 : q ≺ₗ p) : False :=
  seqLt_irrefl p (seqLt_trans h1 h2)

/-- Appending a term below every term of q does not change the comparison with q. -/
theorem seqLt_append_low {i : ℕ} : ∀ {p q : List ℕ}, (∀ v ∈ q, i < v) →
    ((p ≺ₗ q) ↔ (p ++ [i] ≺ₗ q))
  | [], [], _ => by simp
  | [], w :: q, h => by
    simp only [List.nil_append]
    exact ⟨fun _ ↦ .rel (h w (by simp)), fun _ ↦ .nil⟩
  | v :: p, [], _ => by simp
  | v :: p, w :: q, h => by
    have ih := seqLt_append_low (p := p) (q := q) (fun x hx ↦ h x (by simp [hx]))
    simp only [List.cons_append, List.cons_lex_cons_iff, ih]

/-- p ≤ q iff p < q ++ [k], when every term of p is at least k. -/
theorem seqLt_append_high {k : ℕ} : ∀ {p q : List ℕ}, (∀ v ∈ p, k ≤ v) →
    (p = q ∨ (p ≺ₗ q) ↔ (p ≺ₗ q ++ [k]))
  | [], [], _ => by simp
  | [], w :: q, _ => by simp
  | v :: p, [], h => by
    have := h v (by simp)
    simp only [List.nil_append, List.cons_lex_cons_iff, List.not_lex_nil, and_false, or_false,
      reduceCtorEq, false_iff]
    omega
  | v :: p, w :: q, h => by
    have ih := seqLt_append_high (p := p) (q := q) (fun x hx ↦ h x (by simp [hx]))
    simp only [List.cons_append, List.cons_lex_cons_iff, List.cons.injEq, ← ih]
    tauto

end Seq

/-! ### The fragment -/

/-- The subscripts of the fragment: W is Ω and I is I_N. -/
inductive Lev
  | W
  | I
  deriving DecidableEq

namespace Lev

/-- The term of a subscript. -/
def term : Lev → Term
  | W => .Omega
  | I => .IN

/-- τ is a subscript of level at least s. -/
def ge : Lev → Term → Prop
  | W, _ => True
  | I, τ => τ = .IN

/-- τ is a subscript of level above s. -/
def gt : Lev → Term → Prop
  | W, τ => τ = .IN
  | I, _ => False

theorem term_injective {s s' : Lev} (h : s.term = s'.term) : s = s' := by
  cases s <;> cases s' <;> simp_all [term]

theorem ge_of_gt {s : Lev} {τ : Term} (h : s.gt τ) : s.ge τ := by
  cases s <;> simp_all [gt, ge]

theorem eq_of_ge_of_not_gt {s s' : Lev} (h1 : s.ge s'.term) (h2 : ¬ s.gt s'.term) : s' = s := by
  cases s <;> cases s' <;> simp_all [gt, ge, term]

theorem low_of_not_ge {s s' : Lev} (h : ¬ s.ge s'.term) : s = .I ∧ s' = .W := by
  cases s <;> cases s' <;> simp_all [ge, term]

theorem ge_IN (s : Lev) : s.ge .IN := by
  cases s <;> simp [ge]

theorem gt_IN_of_gt {s : Lev} {τ : Term} (h : s.gt τ) : s.gt .IN := by
  cases s <;> simp_all [gt]

end Lev

/-- ψ_σ(a) for the subscript σ of s. -/
abbrev psiL (s : Lev) (a : Term) : Term := .psi s.term .nil a

section Frag

variable (N : ℕ)

/-- The largest j with S^{†j} in the fragment: N for S = 0 and S = ψ_{I_N}(a), and i for
S = T^{†i} (Definition 3.31.8). -/
def dl : Term → ℕ
  | .zero => N
  | .psi .IN _ _ => N
  | .dag i _ => i
  | _ => 0

/-- x is in the fragment of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N} and †. -/
def Frag : Term → Prop
  | .zero => True
  | .Omega => True
  | .IN => True
  | .add a b => (Term.add a b).NFc (cmpA (atomCmp N)) ∧ Frag a ∧ Frag b
  | .phi a b => (Term.phi a b).NFc (cmpA (atomCmp N)) ∧ Frag a ∧ Frag b
  | .psi σ f a => (∃ s : Lev, σ = s.term) ∧ f = .nil ∧ Frag a ∧
      kLt (atomCmp N) (.psi σ .nil a) [a] a = true
  | .dag j a => 0 < j ∧ j ≤ dl N a ∧ Frag a
  | _ => False

variable {N}

theorem Frag.nfc {x : Term} (h : Frag N x) : x.NFc (cmpA (atomCmp N)) := by
  match x, h with
  | .zero, _ => trivial
  | .Omega, _ => trivial
  | .IN, _ => trivial
  | .add _ _, h => exact h.1
  | .phi _ _, h => exact h.1
  | .psi _ _ _, _ => trivial
  | .dag _ _, _ => trivial

theorem Frag.psi_inv {σ : Term} {f : FTerm} {a : Term} (h : Frag N (.psi σ f a)) :
    ∃ s : Lev, σ = s.term ∧ f = .nil ∧ Frag N a ∧
      kLt (atomCmp N) (psiL s a) [a] a = true := by
  obtain ⟨⟨s, rfl⟩, rfl, ha, hK⟩ := h
  exact ⟨s, rfl, rfl, ha, hK⟩

theorem Frag.psiL_inv {s : Lev} {a : Term} (h : Frag N (psiL s a)) :
    Frag N a ∧ kLt (atomCmp N) (psiL s a) [a] a = true :=
  ⟨h.2.2.1, h.2.2.2⟩

/-- An atom of the fragment is Ω, I_N, ψ_σ(a) or S^{†j}. -/
theorem Frag.atom_cases {x : Term} (h : Frag N x) (hx : x.isAtom) :
    x = .Omega ∨ x = .IN ∨
      (∃ s a, x = psiL s a ∧ Frag N a ∧ kLt (atomCmp N) (psiL s a) [a] a = true) ∨
      ∃ j a, x = .dag j a ∧ 0 < j ∧ j ≤ dl N a ∧ Frag N a := by
  match x, h, hx with
  | .Omega, _, _ => exact Or.inl rfl
  | .IN, _, _ => exact Or.inr (Or.inl rfl)
  | .psi _ _ _, h, _ =>
    obtain ⟨s, rfl, rfl, ha, hK⟩ := h.psi_inv
    exact Or.inr (Or.inr (Or.inl ⟨s, _, rfl, ha, hK⟩))
  | .dag j a, h, _ => exact Or.inr (Or.inr (Or.inr ⟨j, a, rfl, h⟩))

/-- The base S of a †-term S^{†j} of the fragment is 0, ψ_{I_N}(b) or a †-term. -/
theorem Frag.dag_base {a : Term} (ha : Frag N a) (h : 0 < dl N a) :
    a = .zero ∨ (∃ b, a = psiL .I b) ∨ ∃ i c, a = .dag i c := by
  match a, ha, h with
  | .zero, _, _ => exact Or.inl rfl
  | .psi _ _ b, ha, h =>
    obtain ⟨s, rfl, rfl, -, -⟩ := ha.psi_inv
    cases s
    · simp [dl, Lev.term] at h
    · exact Or.inr (Or.inl ⟨b, rfl⟩)
  | .dag i c, _, _ => exact Or.inr (Or.inr ⟨i, c, rfl⟩)
  | .Omega, _, h => simp [dl] at h
  | .IN, _, h => simp [dl] at h
  | .add _ _, _, h => simp [dl] at h
  | .phi _ _, _, h => simp [dl] at h

/-- No term of the fragment contains a collapse. -/
theorem Frag.marker_eq : ∀ {x : Term}, Frag N x → marker x = none
  | .zero, _ => by simp [marker]
  | .Omega, _ => by simp [marker]
  | .IN, _ => by simp [marker]
  | .add _ _, _ => by simp [marker]
  | .phi _ _, _ => by simp [marker]
  | .psi _ _ _, h => by
    obtain ⟨s, rfl, rfl, -, -⟩ := h.psi_inv
    cases s <;> simp [marker, Lev.term]
  | .dag _ _, h => by
    simp only [marker]
    exact Frag.marker_eq h.2.2

/-- The †-sequence ⃗i of x = B^{†⃗i} in the fragment is non-increasing: its terms are at least
dl(x). -/
theorem Frag.seq_ge : ∀ {x : Term}, Frag N x → ∀ v ∈ dagSeq x, dl N x ≤ v
  | .dag i a, h, v, hv => by
    simp only [dagSeq, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · have := Frag.seq_ge h.2.2 v hv
      have := h.2.1
      simp only [dl]
      omega
    · simp [dl]
  | .zero, _, _, hv => by simp [dagSeq] at hv
  | .Omega, _, _, hv => by simp [dagSeq] at hv
  | .IN, _, _, hv => by simp [dagSeq] at hv
  | .add _ _, _, _, hv => by simp [dagSeq] at hv
  | .phi _ _, _, _, hv => by simp [dagSeq] at hv
  | .psi _ _ _, _, _, hv => by simp [dagSeq] at hv
  | .ibr _, _, _, hv => by simp [dagSeq] at hv
  | .coll _ _ _, _, _, hv => by simp [dagSeq] at hv

end Frag

/-! ### Occurrence of subterms -/

/-- x occurs in c through +, φ, the arguments of ψ_τ for the subscripts τ with P τ, and the
bases of †-terms if P I_N: †-terms are on the level of I_N. -/
inductive OccT (P : Term → Prop) (x : Term) : Term → Prop
  | refl : OccT P x x
  | addL {a b : Term} : OccT P x a → OccT P x (.add a b)
  | addR {a b : Term} : OccT P x b → OccT P x (.add a b)
  | phiL {a b : Term} : OccT P x a → OccT P x (.phi a b)
  | phiR {a b : Term} : OccT P x b → OccT P x (.phi a b)
  | psiA {σ : Term} {f : FTerm} {a : Term} : P σ → OccT P x a → OccT P x (.psi σ f a)
  | dagB {j : ℕ} {a : Term} : P .IN → OccT P x a → OccT P x (.dag j a)

section Occ

variable {P Q : Term → Prop}

theorem OccT.size_le {x c : Term} (h : OccT P x c) : x.size ≤ c.size := by
  induction h <;> (try simp only [size]) <;> omega

theorem OccT.trans {x y z : Term} (h1 : OccT P x y) (h2 : OccT P y z) : OccT P x z := by
  induction h2 with
  | refl => exact h1
  | addL _ ih => exact .addL ih
  | addR _ ih => exact .addR ih
  | phiL _ ih => exact .phiL ih
  | phiR _ ih => exact .phiR ih
  | psiA hP _ ih => exact .psiA hP ih
  | dagB hP _ ih => exact .dagB hP ih

theorem OccT.mono (hPQ : ∀ τ, P τ → Q τ) {x c : Term} (h : OccT P x c) : OccT Q x c := by
  induction h with
  | refl => exact .refl
  | addL _ ih => exact .addL ih
  | addR _ ih => exact .addR ih
  | phiL _ ih => exact .phiL ih
  | phiR _ ih => exact .phiR ih
  | psiA hP _ ih => exact .psiA (hPQ _ hP) ih
  | dagB hP _ ih => exact .dagB (hPQ _ hP) ih

/-- x ⊑ ψ_σ^f(a) for x ⊑ a, with a smaller length. -/
theorem OccT.size_lt_psi {x σ : Term} {f : FTerm} {a : Term} (h : OccT P x a) :
    x.size < (Term.psi σ f a).size := by
  have := h.size_le
  simp only [size]
  omega

theorem Frag.of_occ {N : ℕ} {x c : Term} (hc : Frag N c) (h : OccT P x c) : Frag N x := by
  induction h with
  | refl => exact hc
  | addL _ ih => exact ih hc.2.1
  | addR _ ih => exact ih hc.2.2
  | phiL _ ih => exact ih hc.2.1
  | phiR _ ih => exact ih hc.2.2
  | psiA _ _ ih => exact ih hc.2.2.1
  | dagB _ _ ih => exact ih hc.2.2

theorem occ_of_mem_atoms {A : Term} : ∀ {c : Term}, A ∈ c.atoms → OccT P A c
  | .zero, h => by simp [atoms] at h
  | .add a b, h => by
    simp only [atoms, List.mem_append] at h
    exact h.elim (fun h ↦ .addL (occ_of_mem_atoms h)) (fun h ↦ .addR (occ_of_mem_atoms h))
  | .phi a b, h => by
    simp only [atoms, List.mem_append] at h
    exact h.elim (fun h ↦ .phiL (occ_of_mem_atoms h)) (fun h ↦ .phiR (occ_of_mem_atoms h))
  | .Omega, h => by simp only [atoms, List.mem_singleton] at h; exact h ▸ .refl
  | .IN, h => by simp only [atoms, List.mem_singleton] at h; exact h ▸ .refl
  | .psi _ _ _, h => by simp only [atoms, List.mem_singleton] at h; exact h ▸ .refl
  | .dag _ _, h => by simp only [atoms, List.mem_singleton] at h; exact h ▸ .refl
  | .ibr _, h => by simp only [atoms, List.mem_singleton] at h; exact h ▸ .refl
  | .coll _ _ _, h => by simp only [atoms, List.mem_singleton] at h; exact h ▸ .refl

end Occ

/-! ### K_X on the fragment -/

section K

variable {N : ℕ} (B : Term → Bool)

@[simp] theorem Kset_psiL (s : Lev) (a : Term) :
    Kset B (psiL s a) = if B (psiL s a) then [] else a :: Kset B a := by
  by_cases h : B (psiL s a) = true <;> cases s <;> simp_all [Kset, KsetF, Lev.term, psiL]

@[simp] theorem Kset_dag (j : ℕ) (a : Term) :
    Kset B (.dag j a) = if B (.dag j a) then [] else Kset B a := by
  by_cases h : B (.dag j a) = true <;> simp_all [Kset]

/-- t ∈ K_X(c) comes from a ψ-term ψ_σ(t) ⊑ c not below X. -/
theorem occ_of_mem_Kset {t : Term} : ∀ {c : Term}, Frag N c → t ∈ Kset B c →
    ∃ s, OccT Lev.W.ge (psiL s t) c ∧ B (psiL s t) = false
  | .zero, _, h => by simp [Kset] at h
  | .Omega, _, h => by simp [Kset] at h
  | .IN, _, h => by simp [Kset] at h
  | .add a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨s, h1, h2⟩ := occ_of_mem_Kset hc.2.1 h; exact ⟨s, .addL h1, h2⟩
    · obtain ⟨s, h1, h2⟩ := occ_of_mem_Kset hc.2.2 h; exact ⟨s, .addR h1, h2⟩
  | .phi a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨s, h1, h2⟩ := occ_of_mem_Kset hc.2.1 h; exact ⟨s, .phiL h1, h2⟩
    · obtain ⟨s, h1, h2⟩ := occ_of_mem_Kset hc.2.2 h; exact ⟨s, .phiR h1, h2⟩
  | .psi σ f a, hc, h => by
    obtain ⟨s, rfl, rfl, ha, -⟩ := hc.psi_inv
    rw [Kset_psiL] at h
    by_cases hB : B (psiL s a) = true
    · simp [hB] at h
    · simp only [hB, Bool.false_eq_true, if_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨s, .refl, by simpa using hB⟩
      · obtain ⟨s', h1, h2⟩ := occ_of_mem_Kset ha h
        exact ⟨s', .psiA trivial h1, h2⟩
  | .dag j a, hc, h => by
    rw [Kset_dag] at h
    by_cases hB : B (.dag j a) = true
    · simp [hB] at h
    · simp only [hB, Bool.false_eq_true, if_false] at h
      obtain ⟨s', h1, h2⟩ := occ_of_mem_Kset hc.2.2 h
      exact ⟨s', .dagB trivial h1, h2⟩

variable {s : Lev}

/-- A ψ-term ψ_σ(y) ⊑_σ c, for c below X a ψ-term or a †-term, lies in (or is) a ψ-term
ψ_σ(z) ⊑_σ c below X. The ψ-terms with a higher subscript are not below X, and the base of a
†-term below X is below X. -/
theorem reach_below (hHigh : ∀ s' z, s.gt s'.term → B (psiL s' z) = false)
    (hDag : ∀ j a, Frag N a → B (.dag j a) = true → a ≠ .zero → B a = true) {y : Term} :
    ∀ {c : Term}, Frag N c → 0 < dl N c ∨ c.isPsi = true → B c = true →
    OccT s.ge (psiL s y) c →
    ∃ z, OccT s.ge (psiL s z) c ∧ B (psiL s z) = true ∧ (z = y ∨ OccT s.ge (psiL s y) z)
  | _, _, _, hB, .refl => ⟨y, .refl, hB, Or.inl rfl⟩
  | .psi σ f a, hc, _, hB, .psiA hP h => by
    obtain ⟨s', rfl, rfl, -, -⟩ := hc.psi_inv
    have hs : s' = s := Lev.eq_of_ge_of_not_gt hP fun hg ↦ by
      rw [hHigh s' a hg] at hB
      cases hB
    subst hs
    exact ⟨a, .refl, hB, Or.inr h⟩
  | .dag j a, hc, _, hB, .dagB hP h => by
    have ha0 : a ≠ .zero := by
      rintro rfl
      cases h
    obtain ⟨z, h1, h2, h3⟩ := reach_below hHigh hDag hc.2.2
      (Or.inl (by have := hc.1; have := hc.2.1; omega)) (hDag j a hc.2.2 hB ha0) h
    exact ⟨z, .dagB hP h1, h2, h3⟩
  | .add _ _, _, hd, _, _ => by simp [dl, isPsi] at hd
  | .phi _ _, _, hd, _, _ => by simp [dl, isPsi] at hd

/-- A ψ-term ψ_σ(y) ⊑_σ c either lies in (or is) a ψ-term ψ_σ(z) ⊑_σ c below X, or is reached
by K_X(c): y ∈ K_X(c) and K_X(y) ⊆ K_X(c). The ψ-terms with a higher subscript are not below X,
and the base of a †-term below X is below X. -/
theorem Kset_reach (hHigh : ∀ s' z, s.gt s'.term → B (psiL s' z) = false)
    (hDag : ∀ j a, Frag N a → B (.dag j a) = true → a ≠ .zero → B a = true) {y : Term} :
    ∀ {c : Term}, Frag N c → OccT s.ge (psiL s y) c →
    (∃ z, OccT s.ge (psiL s z) c ∧ B (psiL s z) = true ∧ (z = y ∨ OccT s.ge (psiL s y) z)) ∨
      (B (psiL s y) = false ∧ y ∈ Kset B c ∧ ∀ t ∈ Kset B y, t ∈ Kset B c)
  | _, _, .refl => by
    by_cases hB : B (psiL s y) = true
    · exact Or.inl ⟨y, .refl, hB, Or.inl rfl⟩
    · exact Or.inr ⟨by simpa using hB, by simp [hB], fun t ht ↦ by simp [hB, ht]⟩
  | .add a b, hc, .addL h => by
    rcases Kset_reach hHigh hDag hc.2.1 h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .addL h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .add a b, hc, .addR h => by
    rcases Kset_reach hHigh hDag hc.2.2 h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .addR h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .phi a b, hc, .phiL h => by
    rcases Kset_reach hHigh hDag hc.2.1 h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .phiL h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .phi a b, hc, .phiR h => by
    rcases Kset_reach hHigh hDag hc.2.2 h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .phiR h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .psi σ f a, hc, .psiA hP h => by
    obtain ⟨s', rfl, rfl, ha, -⟩ := hc.psi_inv
    by_cases hB : B (psiL s' a) = true
    · have hs : s' = s := Lev.eq_of_ge_of_not_gt hP fun hg ↦ by
        rw [hHigh s' a hg] at hB
        cases hB
      subst hs
      exact Or.inl ⟨a, .refl, hB, Or.inr h⟩
    · rcases Kset_reach hHigh hDag ha h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨z, .psiA hP h1, h2, h3⟩
      · exact Or.inr ⟨h1, by simp [hB, h2], fun t ht ↦ by simp [hB, h3 t ht]⟩
  | .dag j a, hc, .dagB hP h => by
    by_cases hB : B (.dag j a) = true
    · have ha0 : a ≠ .zero := by
        rintro rfl
        cases h
      obtain ⟨z, h1, h2, h3⟩ := reach_below B hHigh hDag hc.2.2
        (Or.inl (by have := hc.1; have := hc.2.1; omega)) (hDag j a hc.2.2 hB ha0) h
      exact Or.inl ⟨z, .dagB hP h1, h2, h3⟩
    · rcases Kset_reach hHigh hDag hc.2.2 h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨z, .dagB hP h1, h2, h3⟩
      · exact Or.inr ⟨h1, by simp [hB, h2], fun t ht ↦ by simp [hB, h3 t ht]⟩

/-- K_X(c) is antitone in X: if every atom of c below X is below X', then
K_{X'}(c) ⊆ K_X(c). -/
theorem Kset_anti (B' : Term → Bool) : ∀ {c : Term}, Frag N c →
    (∀ v, OccT Lev.W.ge v c → v.isAtom = true → B v = true → B' v = true) →
    ∀ t ∈ Kset B' c, t ∈ Kset B c
  | .zero, _, _, t, ht => by simp [Kset] at ht
  | .Omega, _, _, t, ht => by simp [Kset] at ht
  | .IN, _, _, t, ht => by simp [Kset] at ht
  | .add a b, hc, hB, t, ht => by
    simp only [Kset, List.mem_append] at ht ⊢
    exact ht.imp (Kset_anti B' hc.2.1 (fun v hv ↦ hB v (.addL hv)) t)
      (Kset_anti B' hc.2.2 (fun v hv ↦ hB v (.addR hv)) t)
  | .phi a b, hc, hB, t, ht => by
    simp only [Kset, List.mem_append] at ht ⊢
    exact ht.imp (Kset_anti B' hc.2.1 (fun v hv ↦ hB v (.phiL hv)) t)
      (Kset_anti B' hc.2.2 (fun v hv ↦ hB v (.phiR hv)) t)
  | .psi σ f a, hc, hB, t, ht => by
    obtain ⟨s, rfl, rfl, ha, -⟩ := hc.psi_inv
    rw [Kset_psiL] at ht ⊢
    by_cases hB' : B' (psiL s a) = true
    · simp [hB'] at ht
    · have hBa : B (psiL s a) = false := by
        by_contra h
        exact hB' (hB _ .refl rfl (by simpa using h))
      simp only [hB', Bool.false_eq_true, if_false, List.mem_cons] at ht
      simp only [hBa, Bool.false_eq_true, if_false, List.mem_cons]
      exact ht.imp id (Kset_anti B' ha (fun v hv ↦ hB v (.psiA trivial hv)) t)
  | .dag j a, hc, hB, t, ht => by
    rw [Kset_dag] at ht ⊢
    by_cases hB' : B' (.dag j a) = true
    · simp [hB'] at ht
    · have hBa : B (.dag j a) = false := by
        by_contra h
        exact hB' (hB _ .refl rfl (by simpa using h))
      simp only [hB', Bool.false_eq_true, if_false] at ht
      simp only [hBa, Bool.false_eq_true, if_false]
      exact Kset_anti B' hc.2.2 (fun v hv ↦ hB v (.dagB trivial hv)) t ht

/-- An element t of K_X(c), for X with subscript σ, is the argument of a ψ-term with a higher
subscript reached through higher subscripts only, or there is a ψ-term ψ_σ(z) ⊑_σ c not below
X. -/
theorem Kset_split (hHigh : ∀ s' z, s.gt s'.term → B (psiL s' z) = false)
    (hLow : ∀ s' z, ¬ s.ge s'.term → B (psiL s' z) = true) {t : Term} :
    ∀ {c : Term}, Frag N c → t ∈ Kset B c →
    (∃ s', s.gt s'.term ∧ OccT s.gt (psiL s' t) c) ∨
      (∃ z, OccT s.ge (psiL s z) c ∧ B (psiL s z) = false)
  | .zero, _, h => by simp [Kset] at h
  | .Omega, _, h => by simp [Kset] at h
  | .IN, _, h => by simp [Kset] at h
  | .add a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · rcases Kset_split hHigh hLow hc.2.1 h with ⟨s', h1, h2⟩ | ⟨z, h1, h2⟩
      exacts [Or.inl ⟨s', h1, .addL h2⟩, Or.inr ⟨z, .addL h1, h2⟩]
    · rcases Kset_split hHigh hLow hc.2.2 h with ⟨s', h1, h2⟩ | ⟨z, h1, h2⟩
      exacts [Or.inl ⟨s', h1, .addR h2⟩, Or.inr ⟨z, .addR h1, h2⟩]
  | .phi a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · rcases Kset_split hHigh hLow hc.2.1 h with ⟨s', h1, h2⟩ | ⟨z, h1, h2⟩
      exacts [Or.inl ⟨s', h1, .phiL h2⟩, Or.inr ⟨z, .phiL h1, h2⟩]
    · rcases Kset_split hHigh hLow hc.2.2 h with ⟨s', h1, h2⟩ | ⟨z, h1, h2⟩
      exacts [Or.inl ⟨s', h1, .phiR h2⟩, Or.inr ⟨z, .phiR h1, h2⟩]
  | .psi σ f a, hc, h => by
    obtain ⟨s', rfl, rfl, ha, -⟩ := hc.psi_inv
    rw [Kset_psiL] at h
    by_cases hB : B (psiL s' a) = true
    · simp [hB] at h
    · simp only [hB, Bool.false_eq_true, if_false, List.mem_cons] at h
      by_cases hge : s.ge s'.term
      · by_cases hg : s.gt s'.term
        · rcases h with rfl | h
          · exact Or.inl ⟨s', hg, .refl⟩
          · rcases Kset_split hHigh hLow ha h with ⟨s'', h1, h2⟩ | ⟨z, h1, h2⟩
            exacts [Or.inl ⟨s'', h1, .psiA hg h2⟩, Or.inr ⟨z, .psiA (Lev.ge_of_gt hg) h1, h2⟩]
        · have hs := Lev.eq_of_ge_of_not_gt hge hg
          subst hs
          exact Or.inr ⟨a, .refl, by simpa using hB⟩
      · exact absurd (hLow s' a hge) hB
  | .dag j a, hc, h => by
    rw [Kset_dag] at h
    by_cases hB : B (.dag j a) = true
    · simp [hB] at h
    · simp only [hB, Bool.false_eq_true, if_false] at h
      rcases Kset_split hHigh hLow hc.2.2 h with ⟨s', h1, h2⟩ | ⟨z, h1, h2⟩
      exacts [Or.inl ⟨s', h1, .dagB (Lev.gt_IN_of_gt h1) h2⟩, Or.inr ⟨z, .dagB s.ge_IN h1, h2⟩]

/-- The argument of a ψ-term with a higher subscript, reached through higher subscripts only,
is in K_X(c). -/
theorem Kset_of_occ_high (hHigh : ∀ s' z, s.gt s'.term → B (psiL s' z) = false)
    (hDagHigh : s.gt .IN → ∀ j a, Frag N a → B (.dag j a) = false) {t : Term}
    {s' : Lev} (hs' : s.gt s'.term) :
    ∀ {c : Term}, Frag N c → OccT s.gt (psiL s' t) c → t ∈ Kset B c
  | _, _, .refl => by rw [Kset_psiL, hHigh s' t hs']; simp
  | .add a b, hc, .addL h => by
    simp only [Kset, List.mem_append]; exact Or.inl (Kset_of_occ_high hHigh hDagHigh hs' hc.2.1 h)
  | .add a b, hc, .addR h => by
    simp only [Kset, List.mem_append]; exact Or.inr (Kset_of_occ_high hHigh hDagHigh hs' hc.2.2 h)
  | .phi a b, hc, .phiL h => by
    simp only [Kset, List.mem_append]; exact Or.inl (Kset_of_occ_high hHigh hDagHigh hs' hc.2.1 h)
  | .phi a b, hc, .phiR h => by
    simp only [Kset, List.mem_append]; exact Or.inr (Kset_of_occ_high hHigh hDagHigh hs' hc.2.2 h)
  | .psi σ f a, hc, .psiA hP h => by
    obtain ⟨s'', rfl, rfl, ha, -⟩ := hc.psi_inv
    rw [Kset_psiL, hHigh s'' a hP]
    simp [Kset_of_occ_high hHigh hDagHigh hs' ha h]
  | .dag j a, hc, .dagB hP h => by
    rw [Kset_dag, hDagHigh hP j a hc.2.2]
    simpa using Kset_of_occ_high hHigh hDagHigh hs' hc.2.2 h

end K

/-! ### The order on the fragment -/

section Eval

variable (N : ℕ)

theorem outerMarker_psiL (s : Lev) (a : Term) : outerMarker (psiL s a) = none := by
  cases s <;> (unfold outerMarker; split <;> simp_all [marker, Lev.term])

theorem outerMarker_Omega : outerMarker .Omega = none := by
  unfold outerMarker
  split <;> simp_all [marker]

@[simp] theorem decomp_psiL (s : Lev) (a : Term) : decomp (psiL s a) = none := by
  cases s <;> simp [decomp, outerMarker_psiL, chainEnd, Lev.term]

@[simp] theorem decomp_psiW (a : Term) : decomp (.psi .Omega .nil a) = none := decomp_psiL .W a

@[simp] theorem decomp_psiI (a : Term) : decomp (.psi .IN .nil a) = none := decomp_psiL .I a

@[simp] theorem decomp_Omega : decomp .Omega = none := by
  simp [decomp, outerMarker_Omega, chainEnd]

theorem outerMarker_of_marker {x : Term} (h : marker x = none) : outerMarker x = none := by
  unfold outerMarker
  split <;> simp_all

theorem decomp_dag {j : ℕ} {a : Term} (h : marker a = none) : decomp (.dag j a) = none := by
  have h' : marker (.dag j a) = none := by simpa [marker] using h
  simp [decomp, outerMarker_of_marker h', chainEnd, isPsi]

theorem atomCmp_lt {x y : Term} (hne : x ≠ y) (h : ltAtom N x y = true) :
    atomCmp N x y = .lt := by
  simp [atomCmp, atomCmpOf, hne, h]

theorem atomCmp_gt {x y : Term} (hne : x ≠ y) (h : ltAtom N x y = false) :
    atomCmp N x y = .gt := by
  simp [atomCmp, atomCmpOf, hne, h]

theorem cmpA_lt_of {x y : Term} (hx : x.isAtom = true) (hy : y.isAtom = true) (hne : x ≠ y)
    (h : ltAtom N x y = true) : cmpA (atomCmp N) x y = .lt := by
  rw [cmpA_atom_atom hx hy]; exact atomCmp_lt N hne h

theorem cmpA_gt_of {x y : Term} (hx : x.isAtom = true) (hy : y.isAtom = true) (hne : x ≠ y)
    (h : ltAtom N x y = false) : cmpA (atomCmp N) x y = .gt := by
  rw [cmpA_atom_atom hx hy]; exact atomCmp_gt N hne h

@[simp] theorem ltAtom_Omega_psiW (a : Term) : ltAtom N .Omega (psiL .W a) = false := by
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, Lev.term, psiL]

/-- ψ_σ(a) < σ. -/
@[simp] theorem ltAtom_psiL_term (s : Lev) (a : Term) : ltAtom N (psiL s a) s.term = true :=
  ltAtom_psi_sub N _ _ a

/-- σ is not below ψ_σ(a). -/
@[simp] theorem ltAtom_term_psiL (s : Lev) (a : Term) : ltAtom N s.term (psiL s a) = false := by
  cases s
  · exact ltAtom_Omega_psiW N a
  · exact IN_ltAtom N _

@[simp] theorem ltAtom_Omega_psiI (a : Term) : ltAtom N .Omega (psiL .I a) = true := by
  rw [ltAtom_eq]
  simp [ltCases, case1, Lev.term, psiL]

@[simp] theorem ltAtom_psiI_Omega (a : Term) : ltAtom N (psiL .I a) .Omega = false := by
  have hIW : cmpA (atomCmp N) .IN .Omega = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (IN_ltAtom N _)
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, Lev.term, psiL, leW, hIW]

@[simp] theorem ltAtom_psiW_psiI (b a : Term) : ltAtom N (psiL .W b) (psiL .I a) = true := by
  have h : cmpA (atomCmp N) .Omega (psiL .I a) = .lt :=
    cmpA_lt_of N rfl rfl (by simp) (ltAtom_Omega_psiI N a)
  rw [ltAtom_eq]
  simp only [psiL, Lev.term] at h
  simp [ltCases, case5a, leW, h, Lev.term, psiL]

@[simp] theorem ltAtom_psiI_psiW (a b : Term) : ltAtom N (psiL .I a) (psiL .W b) = false := by
  have h1 : cmpA (atomCmp N) .IN (psiL .W b) = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (IN_ltAtom N _)
  have h2 : cmpA (atomCmp N) (psiL .I a) .Omega = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (ltAtom_psiI_Omega N a)
  simp only [psiL, Lev.term] at h1 h2
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, lstLevel, sstLevel, marker, chainEnd, Lev.term, psiL, leW, ltW, h1, h2]

@[simp] theorem ltAtom_Omega_dag (k : ℕ) (S : Term) : ltAtom N .Omega (.dag k S) = true := by
  rw [ltAtom_eq]
  simp [ltCases, case1]

theorem ltAtom_dag_Omega {k : ℕ} {S : Term} (hS : marker S = none) :
    ltAtom N (.dag k S) .Omega = false := by
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_dag hS]

/-- †-terms are not below ψ_Ω(a). -/
theorem ltAtom_dag_psiW {j : ℕ} {T : Term} (hT : marker T = none) (a : Term) :
    ltAtom N (.dag j T) (psiL .W a) = false := by
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, lstLevel, sstLevel, marker, chainEnd, decomp_dag hT, Lev.term, psiL]

theorem ltAtom_psiW_dag (b : Term) (k : ℕ) (S : Term) :
    ltAtom N (psiL .W b) (.dag k S) = true := by
  have h : cmpA (atomCmp N) .Omega (.dag k S) = .lt :=
    cmpA_lt_of N rfl rfl (by simp) (ltAtom_Omega_dag N k S)
  rw [ltAtom_eq]
  simp [ltCases, case5a, leW, h, Lev.term, psiL]

/-- Definition 3.35(3): T^{†j} < ψ_{I_N}(a) iff T < ψ_{I_N}(a). -/
theorem ltAtom_dag_psiI {j : ℕ} {T : Term} (hT : marker T = none) (a : Term) :
    ltAtom N (.dag j T) (psiL .I a) = ltW (atomCmp N) T (psiL .I a) := by
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, lstLevel, marker, chainEnd, decomp_dag hT, hT, Lev.term, psiL]

/-- Definition 3.35(3): ψ_{I_N}(b) < S^{†k} iff ψ_{I_N}(b) ≤ S. -/
theorem ltAtom_psiI_dag (b : Term) {k : ℕ} {S : Term} (hS : marker S = none) :
    ltAtom N (psiL .I b) (.dag k S) = leW (atomCmp N) (psiL .I b) S := by
  have h1 : cmpA (atomCmp N) .IN (.dag k S) = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (IN_ltAtom N _)
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, lstLevel, marker, chainEnd, decomp_dag hS, hS, Lev.term, psiL, leW, h1]

/-- Definition 3.35(2). -/
theorem ltAtom_dag_dag {i k : ℕ} {T S : Term} (hT : marker T = none) (hS : marker S = none)
    (hne : Term.dag i T ≠ .dag k S) :
    ltAtom N (.dag i T) (.dag k S) = ((decide (i < k) && ltW (atomCmp N) T (.dag k S)) ||
      (decide (k ≤ i) && leW (atomCmp N) (.dag i T) S)) := by
  rw [ltAtom_eq, if_neg (by simpa using hne)]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, isPsi, decomp_dag hT, decomp_dag hS, hT, hS]

theorem kLt_term_cons (ac : Term → Term → Ordering) (s : Lev) (δ : Term) (xs : List Term)
    (a : Term) : kLt ac δ (s.term :: xs) a = kLt ac δ xs a := by
  cases s <;> simp [kLt, Kset, Lev.term]

theorem kGe_term_cons (ac : Term → Term → Ordering) (s : Lev) (δ : Term) (xs : List Term)
    (b : Term) : kGe ac δ (s.term :: xs) b = kGe ac δ xs b := by
  cases s <;> simp [kGe, Kset, Lev.term]

theorem lxLt_nil (ac : Term → Term → Ordering) (L : Term) : lxLt ac L [] [] = false := by
  simp [lxLt, lxF, diffKey]

/-- Definition 3.35(5b) on the fragment. -/
theorem ltAtom_psiL_psiL (s : Lev) (b a : Term) :
    ltAtom N (psiL s b) (psiL s a) =
      (b != a && ((ltW (atomCmp N) b a && kLt (atomCmp N) (psiL s a) [b] a) ||
        (ltW (atomCmp N) a b && kGe (atomCmp N) (psiL s b) [a] b))) := by
  by_cases hba : b = a
  · subst hba; simp
  have h1 : (psiL s b == psiL s a) = false := by simpa using hba
  have hW : cmpA (atomCmp N) s.term (psiL s a) = .gt :=
    cmpA_gt_of N (by cases s <;> rfl) rfl (by cases s <;> simp [Lev.term])
      (ltAtom_term_psiL N s a)
  have hbW : cmpA (atomCmp N) (psiL s b) s.term = .lt :=
    cmpA_lt_of N rfl (by cases s <;> rfl) (by cases s <;> simp [Lev.term])
      (ltAtom_psiL_term N s b)
  have hWW : cmpA (atomCmp N) s.term s.term = .eq := cmpA_self _ _ (fun A _ ↦ atomCmp_self N A)
  have hba' : (b == a) = false := beq_false_of_ne hba
  have kl := kLt_term_cons (atomCmp N) s (psiL s a) [b] a
  have kg := kGe_term_cons (atomCmp N) s (psiL s b) [a] b
  rw [ltAtom_eq]
  cases s <;> simp only [Lev.term] at h1 hW hbW hWW kl kg <;>
    simp only [h1, ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6,
      case7, case8, layerOf, decomp_psiL, isStT, marker, chainEnd, leW, ltW, hW, hbW, hWW,
      kl, kg, FTerm.fld, FTerm.toList, lxLt_nil, Lev.term] <;>
    simp [hba', hba, psiL, Lev.term, beq_false_of_ne (show Term.psi .IN .nil b ≠ .Omega by simp)]

end Eval

/-! ### Unfolding the comparisons -/

section Unfold

variable (N : ℕ)

@[simp] theorem size_psiL (s : Lev) (a : Term) : (psiL s a).size = a.size + 2 := by
  cases s <;> simp [size, FTerm.size, Lev.term] <;> omega

theorem isAtom_of_mem_atoms {A : Term} : ∀ {x : Term}, A ∈ x.atoms → A.isAtom = true
  | .zero, h => by simp [atoms] at h
  | .add a b, h => by
    simp only [atoms, List.mem_append] at h
    exact h.elim isAtom_of_mem_atoms isAtom_of_mem_atoms
  | .phi a b, h => by
    simp only [atoms, List.mem_append] at h
    exact h.elim isAtom_of_mem_atoms isAtom_of_mem_atoms
  | .Omega, h | .IN, h | .psi _ _ _, h | .dag _ _, h | .ibr _, h | .coll _ _ _, h => by
    simp only [atoms, List.mem_singleton] at h
    subst h
    rfl

theorem atomCmp_eq_lt_iff {x y : Term} :
    atomCmp N x y = .lt ↔ x ≠ y ∧ ltAtom N x y = true := by
  unfold atomCmp atomCmpOf
  by_cases h : x = y
  · subst h; simp
  · cases ltAtom N x y <;> simp [h]

/-- On atoms, "below δ" in K_δ is the order of atoms. -/
theorem ltW_atoms {x δ : Term} (hx : x.isAtom = true) (hδ : δ.isAtom = true) :
    ltW (atomCmp N) x δ = ltAtom N x δ := by
  rw [ltW, cmpA_atom_atom hx hδ]
  by_cases h : x = δ
  · subst h; simp
  · cases hl : ltAtom N x δ <;> simp [atomCmp, atomCmpOf, h, hl]

theorem lt_psiL_iff (s : Lev) (b a : Term) : ltAtom N (psiL s b) (psiL s a) = true ↔
    b ≠ a ∧ ((cmpA (atomCmp N) b a = .lt ∧ kLt (atomCmp N) (psiL s a) [b] a = true) ∨
      (cmpA (atomCmp N) a b = .lt ∧ kGe (atomCmp N) (psiL s b) [a] b = true)) := by
  rw [ltAtom_psiL_psiL]
  simp [ltW]

theorem kLt_single (ac : Term → Term → Ordering) (δ b a : Term) :
    kLt ac δ [b] a = true ↔ ∀ t ∈ Kset (fun y ↦ ltW ac y δ) b, cmpA ac t a = .lt := by
  simp [kLt, ltW]

theorem kGe_single (ac : Term → Term → Ordering) (δ a b : Term) :
    kGe ac δ [a] b = true ↔ ∃ t ∈ Kset (fun y ↦ ltW ac y δ) a, cmpA ac b t ≠ .gt := by
  simp [kGe, leW]

theorem kGe_eq_not_kLt (ac : Term → Term → Ordering) (δ b a : Term)
    (h : ∀ t ∈ Kset (fun y ↦ ltW ac y δ) b, cmpA ac a t = (cmpA ac t a).swap) :
    kGe ac δ [b] a = !kLt ac δ [b] a := by
  have key : kGe ac δ [b] a = true ↔ ¬ kLt ac δ [b] a = true := by
    rw [kGe_single, kLt_single]
    push Not
    refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
    rw [h t ht]
    cases cmpA ac t a <;> simp
  cases h1 : kGe ac δ [b] a <;> cases h2 : kLt ac δ [b] a <;> simp_all

end Unfold

/-! ### Levels -/

section Levels

variable {N : ℕ}

/-- An atom of the fragment. -/
def AtomP (N : ℕ) (x : Term) : Prop := x.isAtom = true ∧ Frag N x

theorem AtomP.of_psiL {s : Lev} {a : Term} (h : Frag N (psiL s a)) : AtomP N (psiL s a) :=
  ⟨rfl, h⟩

/-- The level of an atom of the fragment: ψ_Ω(a) < Ω < {ψ_{I_N}(a), S^{†j}} < I_N. -/
def lv : Term → ℕ
  | .Omega => 1
  | .IN => 3
  | .psi .IN _ _ => 2
  | .dag _ _ => 2
  | _ => 0

@[simp] theorem lv_Omega : lv .Omega = 1 := rfl

@[simp] theorem lv_IN : lv .IN = 3 := rfl

@[simp] theorem lv_psiW (a : Term) : lv (psiL .W a) = 0 := rfl

@[simp] theorem lv_psiI (a : Term) : lv (psiL .I a) = 2 := rfl

@[simp] theorem lv_dag (j : ℕ) (a : Term) : lv (.dag j a) = 2 := rfl

theorem lv_of_isDag {x : Term} (h : x.isDag = true) : lv x = 2 := by
  cases x <;> simp_all [isDag]

/-- Atoms of different levels are ordered by level. -/
theorem lt_of_lv {x y : Term} (hx : AtomP N x) (hy : AtomP N y) (h : lv x < lv y) :
    ltAtom N x y = true ∧ ltAtom N y x = false := by
  rcases hx.2.atom_cases hx.1 with rfl | rfl | ⟨s, b, rfl, -, -⟩ | ⟨j, T, rfl, -, -, hT⟩ <;>
    rcases hy.2.atom_cases hy.1 with rfl | rfl | ⟨s', a, rfl, -, -⟩ | ⟨k, S, rfl, -, -, hS⟩
  · simp at h
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩
  · cases s'
    · simp at h
    · exact ⟨ltAtom_Omega_psiI N a, ltAtom_psiI_Omega N a⟩
  · exact ⟨ltAtom_Omega_dag N k S, ltAtom_dag_Omega N hS.marker_eq⟩
  · simp at h
  · simp at h
  · cases s' <;> simp at h
  · simp at h
  · cases s
    · exact ⟨ltAtom_psiL_term N .W b, ltAtom_Omega_psiW N b⟩
    · simp at h
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩
  · cases s <;> cases s'
    · simp at h
    · exact ⟨ltAtom_psiW_psiI N b a, ltAtom_psiI_psiW N a b⟩
    · simp at h
    · simp at h
  · cases s
    · exact ⟨ltAtom_psiW_dag N b k S, ltAtom_dag_psiW N hS.marker_eq b⟩
    · simp at h
  · simp at h
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩
  · cases s' <;> simp at h
  · simp at h

theorem lv_le_of_lt {x y : Term} (hx : AtomP N x) (hy : AtomP N y)
    (h : ltAtom N x y = true) : lv x ≤ lv y := by
  by_contra h'
  rw [(lt_of_lv hy hx (by omega)).2] at h
  cases h

/-- Two different atoms of the same level are ψ-terms with the same subscript, or atoms on the
level of I_N one of which is a †-term. -/
theorem same_lv {x y : Term} (hx : AtomP N x) (hy : AtomP N y) (h : lv x = lv y)
    (hne : x ≠ y) : (∃ s b a, x = psiL s b ∧ y = psiL s a) ∨
      (lv x = 2 ∧ lv y = 2 ∧ (x.isDag = true ∨ y.isDag = true)) := by
  rcases hx.2.atom_cases hx.1 with rfl | rfl | ⟨s, b, rfl, -, -⟩ | ⟨j, T, rfl, -, -, -⟩ <;>
    rcases hy.2.atom_cases hy.1 with rfl | rfl | ⟨s', a, rfl, -, -⟩ | ⟨k, S, rfl, -, -, -⟩
  · exact absurd rfl hne
  · simp at h
  · cases s' <;> simp at h
  · simp at h
  · simp at h
  · exact absurd rfl hne
  · cases s' <;> simp at h
  · simp at h
  · cases s <;> simp at h
  · cases s <;> simp at h
  · cases s <;> cases s'
    · exact Or.inl ⟨_, _, _, rfl, rfl⟩
    · simp at h
    · simp at h
    · exact Or.inl ⟨_, _, _, rfl, rfl⟩
  · cases s
    · simp at h
    · exact Or.inr ⟨rfl, rfl, Or.inr rfl⟩
  · simp at h
  · simp at h
  · cases s'
    · simp at h
    · exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩
  · exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩

/-- ψ-terms with a higher subscript are not below ψ_σ(c). -/
theorem below_high (s : Lev) (c : Term) :
    ∀ s' z, s.gt s'.term → ltW (atomCmp N) (psiL s' z) (psiL s c) = false := by
  intro s' z h
  rw [ltW_atoms N rfl rfl]
  cases s <;> cases s'
  · simp [Lev.gt, Lev.term] at h
  · exact ltAtom_psiI_psiW N z c
  · simp [Lev.gt] at h
  · simp [Lev.gt] at h

/-- ψ-terms with a lower subscript are below ψ_σ(c). -/
theorem below_low (s : Lev) (c : Term) :
    ∀ s' z, ¬ s.ge s'.term → ltW (atomCmp N) (psiL s' z) (psiL s c) = true := by
  intro s' z h
  obtain ⟨rfl, rfl⟩ := Lev.low_of_not_ge h
  rw [ltW_atoms N rfl rfl]
  exact ltAtom_psiW_psiI N z c

/-- The base of a †-term below ψ_σ(c) is below ψ_σ(c). -/
theorem below_dag (s : Lev) (c : Term) : ∀ j a, Frag N a →
    ltW (atomCmp N) (.dag j a) (psiL s c) = true → a ≠ .zero →
    ltW (atomCmp N) a (psiL s c) = true := by
  intro j a ha h _
  rw [ltW_atoms N rfl rfl] at h
  cases s
  · rw [ltAtom_dag_psiW N ha.marker_eq] at h
    cases h
  · rwa [ltAtom_dag_psiI N ha.marker_eq] at h

/-- †-terms are not below ψ_Ω(c). -/
theorem below_dag_high (s : Lev) (c : Term) : s.gt .IN → ∀ j a, Frag N a →
    ltW (atomCmp N) (.dag j a) (psiL s c) = false := by
  intro hs j a ha
  cases s
  · rw [ltW_atoms N rfl rfl]
    exact ltAtom_dag_psiW N ha.marker_eq c
  · simp [Lev.gt] at hs

end Levels

/-! ### The level of I_N: bases and †-sequences -/

section Key

variable {N : ℕ}

@[simp] theorem dagBase_dag (i : ℕ) (a : Term) : dagBase (.dag i a) = dagBase a := rfl

@[simp] theorem dagBase_psi (σ : Term) (f : FTerm) (a : Term) :
    dagBase (.psi σ f a) = .psi σ f a := rfl

@[simp] theorem dagBase_zero : dagBase .zero = .zero := rfl

@[simp] theorem dagSeq_dag (i : ℕ) (a : Term) : dagSeq (.dag i a) = dagSeq a ++ [i] := rfl

@[simp] theorem dagSeq_psi (σ : Term) (f : FTerm) (a : Term) : dagSeq (.psi σ f a) = [] := rfl

@[simp] theorem dagSeq_zero : dagSeq .zero = [] := rfl

theorem size_dagBase_le : ∀ x : Term, (dagBase x).size ≤ x.size
  | .dag i a => by
    have := size_dagBase_le a
    simp only [dagBase_dag, size]
    omega
  | .zero => le_refl _
  | .Omega => le_refl _
  | .IN => le_refl _
  | .add _ _ => le_refl _
  | .phi _ _ => le_refl _
  | .psi _ _ _ => le_refl _
  | .ibr _ => le_refl _
  | .coll _ _ _ => le_refl _

theorem size_dagBase_lt {x : Term} (h : x.isDag = true) : (dagBase x).size < x.size := by
  cases x with
  | dag i a =>
    have := size_dagBase_le a
    simp only [dagBase_dag, size]
    omega
  | _ => simp [isDag] at h

theorem eq_of_base_seq {x y : Term} (h1 : dagBase x = dagBase y) (h2 : dagSeq x = dagSeq y) :
    x = y := by
  rw [← dags_dagBase_dagSeq x, ← dags_dagBase_dagSeq y, h1, h2]

/-- An atom on the level of I_N: ψ_{I_N}(a) or a †-term of the fragment. -/
def L2 (N : ℕ) (x : Term) : Prop := AtomP N x ∧ lv x = 2

theorem L2.cases {x : Term} (h : L2 N x) :
    (∃ a, x = psiL .I a) ∨ ∃ j T, x = .dag j T ∧ 0 < j ∧ j ≤ dl N T ∧ Frag N T := by
  obtain ⟨⟨hx, hf⟩, h2⟩ := h
  rcases hf.atom_cases hx with rfl | rfl | ⟨s, b, rfl, -, -⟩ | ⟨j, T, rfl, h3, h4, h5⟩
  · simp at h2
  · simp at h2
  · cases s
    · simp at h2
    · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr ⟨j, T, rfl, h3, h4, h5⟩

/-- The base S of a †-term S^{†j} of the fragment is 0 or on the level of I_N. -/
theorem L2.of_base {T : Term} (hT : Frag N T) (h : 0 < dl N T) : T = .zero ∨ L2 N T := by
  rcases hT.dag_base h with rfl | ⟨b, rfl⟩ | ⟨i, c, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨rfl, hT⟩, rfl⟩
  · exact Or.inr ⟨⟨rfl, hT⟩, rfl⟩

/-- The possible bases: 0 and ψ_{I_N}(b). -/
def BaseP (N : ℕ) (u : Term) : Prop := u = .zero ∨ ∃ b, u = psiL .I b ∧ Frag N (psiL .I b)

theorem L2.base : ∀ {x : Term}, L2 N x → BaseP N (dagBase x)
  | .dag j T, h => by
    have hT : Frag N (.dag j T) := h.1.2
    rw [dagBase_dag]
    rcases L2.of_base hT.2.2 (by have := hT.1; have := hT.2.1; omega) with rfl | hT'
    · exact Or.inl rfl
    · exact L2.base hT'
  | .psi σ f a, h => by
    rcases h.cases with ⟨a', h'⟩ | ⟨j, T, h', -⟩
    · rw [dagBase_psi]
      exact Or.inr ⟨a', h', h' ▸ h.1.2⟩
    · cases h'
  | .zero, h | .Omega, h | .IN, h | .add _ _, h | .phi _ _, h | .ibr _, h | .coll _ _ _, h => by
    rcases h.cases with ⟨a', h'⟩ | ⟨j, T, h', -⟩ <;> cases h'

theorem L2.seq_ne_nil {x : Term} (h : L2 N x) (hb : dagBase x = .zero) : dagSeq x ≠ [] := by
  rcases h.cases with ⟨a, rfl⟩ | ⟨j, T, rfl, -⟩
  · simp at hb
  · simp

/-- The order on the level of I_N, read off the bases and the †-sequences. -/
def KeyLt (N : ℕ) (x y : Term) : Prop :=
  cmpA (atomCmp N) (dagBase x) (dagBase y) = .lt ∨
    (dagBase x = dagBase y ∧ (dagSeq x ≺ₗ dagSeq y))

theorem cmpA_lt_iff_ltAtom {x y : Term} (hx : x.isAtom = true) (hy : y.isAtom = true) :
    cmpA (atomCmp N) x y = .lt ↔ ltAtom N x y = true := by
  rw [cmpA_atom_atom hx hy, atomCmp_eq_lt_iff]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  simp at h

theorem cmpA_zero_ne_lt (x : Term) : cmpA (atomCmp N) x .zero ≠ .lt := by
  by_cases hx : x = .zero
  · subst hx
    simp
  · rw [cmpA_zero_right hx]
    simp

/-- T^{†i} < v iff T < v, when the terms of the †-sequence of v are above i. -/
theorem keyLt_ltW {i : ℕ} {T v : Term} (hT : T = .zero ∨ L2 N T) (hv : L2 N v)
    (hi : ∀ w ∈ dagSeq v, i < w) (IH : L2 N T → (ltAtom N T v = true ↔ KeyLt N T v)) :
    ltW (atomCmp N) T v = true ↔ KeyLt N (.dag i T) v := by
  rcases hT with rfl | hT
  · have hv0 : v ≠ .zero := by
      rintro rfl
      exact absurd hv.1.1 (by simp [isAtom])
    simp only [ltW, cmpA_zero_left hv0, beq_self_eq_true, true_iff]
    unfold KeyLt
    simp only [dagBase_dag, dagBase_zero, dagSeq_dag, dagSeq_zero, List.nil_append]
    by_cases hb : dagBase v = .zero
    · refine Or.inr ⟨hb.symm, ?_⟩
      have h0 : [] ≺ₗ dagSeq v := by
        rcases List.lex_nil_or_eq_nil (r := fun x y : ℕ ↦ x < y) (dagSeq v) with h | h
        · exact h
        · exact absurd h (L2.seq_ne_nil hv hb)
      simpa using (seqLt_append_low (p := []) hi).1 h0
    · exact Or.inl (cmpA_zero_left hb)
  · rw [ltW_atoms N hT.1.1 hv.1.1, IH hT]
    unfold KeyLt
    rw [dagBase_dag, dagSeq_dag, ← seqLt_append_low hi]

/-- u < S^{†k} iff u ≤ S, when the terms of the †-sequence of u are at least k. -/
theorem keyLt_leW {k : ℕ} {u S : Term} (hu : L2 N u) (hS : S = .zero ∨ L2 N S)
    (hk : ∀ w ∈ dagSeq u, k ≤ w) (IH : L2 N S → (ltAtom N u S = true ↔ KeyLt N u S)) :
    leW (atomCmp N) u S = true ↔ KeyLt N u (.dag k S) := by
  rcases hS with rfl | hS
  · have hu0 : u ≠ .zero := by
      rintro rfl
      exact absurd hu.1.1 (by simp [isAtom])
    simp only [leW, cmpA_zero_right hu0, bne_self_eq_false, Bool.false_eq_true, false_iff]
    unfold KeyLt
    simp only [dagBase_dag, dagBase_zero, dagSeq_dag, dagSeq_zero]
    rintro (h | ⟨hb, hs⟩)
    · exact cmpA_zero_ne_lt _ h
    · have := (seqLt_append_high (q := []) hk).2 hs
      simp only [List.not_lex_nil, or_false] at this
      exact L2.seq_ne_nil hu hb this
  · have key : leW (atomCmp N) u S = true ↔ u = S ∨ ltAtom N u S = true := by
      rw [leW, cmpA_atom_atom hu.1.1 hS.1.1]
      unfold atomCmp atomCmpOf
      by_cases h : u = S
      · subst h
        simp
      · cases hl : ltAtom N u S <;> simp [h]
    rw [key, IH hS]
    unfold KeyLt
    rw [dagBase_dag, dagSeq_dag, ← seqLt_append_high hk]
    constructor
    · rintro (rfl | h | ⟨h1, h2⟩)
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, Or.inr h2⟩
    · rintro (h | ⟨h1, h2 | h2⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (eq_of_base_seq h1 h2)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem ltAtom_L2_aux : ∀ n : ℕ, ∀ {x y : Term}, x.size + y.size ≤ n → L2 N x → L2 N y →
    (ltAtom N x y = true ↔ KeyLt N x y)
  | 0, x, _, hn, _, _ => absurd hn (by have := size_pos x; omega)
  | n + 1, x, y, hn, hx, hy => by
    rcases hx.cases with ⟨b, rfl⟩ | ⟨i, T, rfl, hi0, hiT, hT⟩ <;>
      rcases hy.cases with ⟨a, rfl⟩ | ⟨k, S, rfl, hk0, hkS, hS⟩
    · -- ψ_{I_N}(b) and ψ_{I_N}(a)
      unfold KeyLt
      simp only [dagBase_psi, dagSeq_psi, List.not_lex_nil, and_false, or_false]
      exact (cmpA_lt_iff_ltAtom rfl rfl).symm
    · -- ψ_{I_N}(b) and S^{†k}: case 3
      rw [ltAtom_psiI_dag N b hS.marker_eq]
      exact keyLt_leW hx (L2.of_base hS (by omega)) (by simp)
        fun hS' ↦ ltAtom_L2_aux n (by simp only [size] at hn ⊢; omega) hx hS'
    · -- T^{†i} and ψ_{I_N}(a): case 3
      rw [ltAtom_dag_psiI N hT.marker_eq a]
      exact keyLt_ltW (L2.of_base hT (by omega)) hy (by simp)
        fun hT' ↦ ltAtom_L2_aux n (by simp only [size] at hn ⊢; omega) hT' hy
    · -- T^{†i} and S^{†k}: case 2
      by_cases he : Term.dag i T = .dag k S
      · rw [he, ltAtom_irrefl]
        unfold KeyLt
        simp [cmpA_self _ _ (fun A _ ↦ atomCmp_self N A)]
      · rw [ltAtom_dag_dag N hT.marker_eq hS.marker_eq he]
        rcases Nat.lt_or_ge i k with hik | hki
        · simp only [decide_eq_true hik, Bool.true_and, decide_eq_false (Nat.not_le.2 hik),
            Bool.false_and, Bool.or_false]
          exact keyLt_ltW (L2.of_base hT (by omega)) hy
            (fun w hw ↦ lt_of_lt_of_le hik (by simpa [dl] using hy.1.2.seq_ge w hw))
            fun hT' ↦ ltAtom_L2_aux n (by simp only [size] at hn ⊢; omega) hT' hy
        · simp only [decide_eq_false (Nat.not_lt.2 hki), Bool.false_and, decide_eq_true hki,
            Bool.true_and, Bool.false_or]
          exact keyLt_leW hx (L2.of_base hS (by omega))
            (fun w hw ↦ le_trans hki (by simpa [dl] using hx.1.2.seq_ge w hw))
            fun hS' ↦ ltAtom_L2_aux n (by simp only [size] at hn ⊢; omega) hx hS'

/-- The order on the level of I_N (cases 2 and 3 of Definition 3.35): for x = B^{†⃗i} and
y = C^{†⃗k}, x < y iff B < C, or B = C and ⃗i <_lex ⃗k. -/
theorem ltAtom_L2 {x y : Term} (hx : L2 N x) (hy : L2 N y) : ltAtom N x y = true ↔ KeyLt N x y :=
  ltAtom_L2_aux _ le_rfl hx hy

/-- Two different bases compare like the atoms of a linear order if the ψ-terms among them
do. -/
theorem base_cmp {u v : Term} (hu : BaseP N u) (hv : BaseP N v) (hne : u ≠ v)
    (H : ∀ b a, Frag N (psiL .I b) → Frag N (psiL .I a) → u = psiL .I b → v = psiL .I a →
      b ≠ a → ltAtom N (psiL .I a) (psiL .I b) = !ltAtom N (psiL .I b) (psiL .I a)) :
    cmpA (atomCmp N) v u = (cmpA (atomCmp N) u v).swap ∧ cmpA (atomCmp N) u v ≠ .eq := by
  rcases hu with rfl | ⟨b, rfl, hb⟩ <;> rcases hv with rfl | ⟨a, rfl, ha⟩
  · exact absurd rfl hne
  · rw [cmpA_zero_left (by simp), cmpA_zero_right (by simp)]
    simp
  · rw [cmpA_zero_left (by simp), cmpA_zero_right (by simp)]
    simp
  · have hba : b ≠ a := fun h ↦ hne (h ▸ rfl)
    have h := H b a hb ha rfl rfl hba
    rw [cmpA_atom_atom rfl rfl, cmpA_atom_atom rfl rfl]
    unfold atomCmp atomCmpOf
    have hne' : psiL .I a ≠ psiL .I b := Ne.symm hne
    simp only [hne, hne', beq_iff_eq, if_false, h]
    cases ltAtom N (psiL .I b) (psiL .I a) <;> simp

/-- Trichotomy of KeyLt for x ≠ y, given trichotomy of their bases. -/
theorem keyLt_tri {x y : Term} (hne : x ≠ y)
    (hb : dagBase x ≠ dagBase y → cmpA (atomCmp N) (dagBase y) (dagBase x) =
      (cmpA (atomCmp N) (dagBase x) (dagBase y)).swap ∧
      cmpA (atomCmp N) (dagBase x) (dagBase y) ≠ .eq) :
    KeyLt N y x ↔ ¬ KeyLt N x y := by
  unfold KeyLt
  by_cases he : dagBase x = dagBase y
  · have hs : dagSeq x ≠ dagSeq y := fun h ↦ hne (eq_of_base_seq he h)
    rw [he, cmpA_self _ _ (fun A _ ↦ atomCmp_self N A)]
    simp only [reduceCtorEq, false_or, true_and]
    exact ⟨fun h h' ↦ seqLt_asymm h h', fun h ↦ (seqLt_tri hs).resolve_left h⟩
  · obtain ⟨hsw, hne'⟩ := hb he
    have he' : dagBase y ≠ dagBase x := Ne.symm he
    simp only [he, he', false_and, or_false, hsw]
    cases h : cmpA (atomCmp N) (dagBase x) (dagBase y) <;> simp_all

/-- Transitivity of the comparison of bases. -/
theorem base_trans {u v w : Term} (hu : BaseP N u) (hv : BaseP N v) (hw : BaseP N w)
    (H : ∀ b a c, Frag N (psiL .I b) → Frag N (psiL .I a) → Frag N (psiL .I c) →
      u = psiL .I b → v = psiL .I a → w = psiL .I c →
      ltAtom N (psiL .I b) (psiL .I a) = true → ltAtom N (psiL .I a) (psiL .I c) = true →
      ltAtom N (psiL .I b) (psiL .I c) = true)
    (h1 : cmpA (atomCmp N) u v = .lt) (h2 : cmpA (atomCmp N) v w = .lt) :
    cmpA (atomCmp N) u w = .lt := by
  have hv0 : v ≠ .zero := by
    rintro rfl
    exact cmpA_zero_ne_lt u h1
  have hw0 : w ≠ .zero := by
    rintro rfl
    exact cmpA_zero_ne_lt v h2
  rcases hu with rfl | ⟨b, rfl, hb⟩
  · exact cmpA_zero_left hw0
  · obtain ⟨a, rfl, ha⟩ := hv.resolve_left hv0
    obtain ⟨c, rfl, hc⟩ := hw.resolve_left hw0
    rw [cmpA_lt_iff_ltAtom rfl rfl] at h1 h2 ⊢
    exact H b a c hb ha hc rfl rfl rfl h1 h2

/-- Transitivity of KeyLt, given transitivity of the bases. -/
theorem keyLt_trans {x y z : Term}
    (hb : cmpA (atomCmp N) (dagBase x) (dagBase y) = .lt →
      cmpA (atomCmp N) (dagBase y) (dagBase z) = .lt →
      cmpA (atomCmp N) (dagBase x) (dagBase z) = .lt)
    (h1 : KeyLt N x y) (h2 : KeyLt N y z) : KeyLt N x z := by
  rcases h1 with h1 | ⟨e1, s1⟩ <;> rcases h2 with h2 | ⟨e2, s2⟩
  · exact Or.inl (hb h1 h2)
  · exact Or.inl (by rw [← e2]; exact h1)
  · exact Or.inl (by rw [e1]; exact h2)
  · exact Or.inr ⟨e1.trans e2, seqLt_trans s1 s2⟩

end Key

/-! ### The induction -/

section Induction

/-- < is a strict linear order on the atoms of the fragment of length at most n. -/
structure LinLe (N n : ℕ) : Prop where
  tri : ∀ {x y : Term}, AtomP N x → AtomP N y → x.size ≤ n → y.size ≤ n → x ≠ y →
    ltAtom N y x = !ltAtom N x y
  trans : ∀ {x y z : Term}, AtomP N x → AtomP N y → AtomP N z → x.size ≤ n → y.size ≤ n →
    z.size ≤ n → ltAtom N x y = true → ltAtom N y z = true → ltAtom N x z = true

/-- Trichotomy and asymmetry on the atoms of the fragment of length at most m. -/
def TriLe (N m : ℕ) : Prop :=
  ∀ {x y : Term}, AtomP N x → AtomP N y → x.size ≤ m → y.size ≤ m → x ≠ y →
    ltAtom N y x = !ltAtom N x y

variable {N n m : ℕ}

theorem TriLe.asymm (H : TriLe N m) {x y : Term} (hx : AtomP N x) (hy : AtomP N y)
    (hxm : x.size ≤ m) (hym : y.size ≤ m) (h : ltAtom N x y = true) : ltAtom N y x = false := by
  by_cases he : x = y
  · subst he; simp at h
  · rw [H hx hy hxm hym he, h]; rfl

theorem TriLe.eq_or_lt (H : TriLe N m) {x y : Term} (hx : AtomP N x) (hy : AtomP N y)
    (hxm : x.size ≤ m) (hym : y.size ≤ m) (h : ltAtom N x y = false) :
    x = y ∨ ltAtom N y x = true := by
  by_cases he : x = y
  · exact Or.inl he
  · rw [H hx hy hxm hym he, h]; exact Or.inr rfl

theorem LinLe.isLinOn (H : LinLe N n) {S : Finset Term}
    (hS : ∀ A ∈ S, AtomP N A ∧ A.size ≤ n) : IsLinOn (atomCmp N) S where
  eq_iff A _ B _ := by
    unfold atomCmp atomCmpOf
    by_cases h : A = B
    · subst h; simp
    · cases ltAtom N A B <;> simp [h]
  swap A hA B hB := by
    by_cases h : A = B
    · subst h; simp
    · have ht := H.tri (hS A hA).1 (hS B hB).1 (hS A hA).2 (hS B hB).2 h
      cases hl : ltAtom N A B <;>
        simp [atomCmp, atomCmpOf, h, Ne.symm h, hl, ht]
  trans A hA B hB C hC h1 h2 := by
    rw [atomCmp_eq_lt_iff] at h1 h2 ⊢
    refine ⟨fun hAC ↦ ?_, H.trans (hS A hA).1 (hS B hB).1 (hS C hC).1 (hS A hA).2 (hS B hB).2
      (hS C hC).2 h1.2 h2.2⟩
    subst hAC
    have ht := H.tri (hS A hA).1 (hS B hB).1 (hS A hA).2 (hS B hB).2 h1.1
    rw [h1.2] at ht
    rw [ht] at h2
    cases h2.2

theorem mem_atoms_good {x A : Term} (hx : Frag N x) (hxn : x.size ≤ n) (hA : A ∈ x.atoms) :
    AtomP N A ∧ A.size ≤ n :=
  ⟨⟨isAtom_of_mem_atoms hA, hx.of_occ (occ_of_mem_atoms (P := Lev.W.ge) hA)⟩,
    le_trans (occ_of_mem_atoms (P := Lev.W.ge) hA).size_le hxn⟩

theorem LinLe.cmp_swap (H : LinLe N n) {x y : Term} (hx : Frag N x) (hy : Frag N y)
    (hxn : x.size ≤ n) (hyn : y.size ≤ n) :
    cmpA (atomCmp N) y x = (cmpA (atomCmp N) x y).swap :=
  cmpA_swap (S := (x.atoms ++ y.atoms).toFinset)
    (H.isLinOn fun A hA ↦ by
      rcases List.mem_append.1 (List.mem_toFinset.1 hA) with h | h
      exacts [mem_atoms_good hx hxn h, mem_atoms_good hy hyn h])
    (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA]) hx.nfc hy.nfc

theorem LinLe.cmp_eq_iff (H : LinLe N n) {x y : Term} (hx : Frag N x) (hy : Frag N y)
    (hxn : x.size ≤ n) (hyn : y.size ≤ n) : cmpA (atomCmp N) x y = .eq ↔ x = y :=
  cmpA_eq_iff (S := (x.atoms ++ y.atoms).toFinset)
    (H.isLinOn fun A hA ↦ by
      rcases List.mem_append.1 (List.mem_toFinset.1 hA) with h | h
      exacts [mem_atoms_good hx hxn h, mem_atoms_good hy hyn h])
    (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA]) hx.nfc

theorem LinLe.cmp_trans (H : LinLe N n) {x y z : Term} (hx : Frag N x) (hy : Frag N y)
    (hz : Frag N z) (hxn : x.size ≤ n) (hyn : y.size ≤ n) (hzn : z.size ≤ n)
    (h1 : cmpA (atomCmp N) x y = .lt) (h2 : cmpA (atomCmp N) y z = .lt) :
    cmpA (atomCmp N) x z = .lt :=
  cmpA_trans (S := (x.atoms ++ y.atoms ++ z.atoms).toFinset)
    (H.isLinOn fun A hA ↦ by
      rcases List.mem_append.1 (List.mem_toFinset.1 hA) with h | h
      · rcases List.mem_append.1 h with h | h
        exacts [mem_atoms_good hx hxn h, mem_atoms_good hy hyn h]
      · exact mem_atoms_good hz hzn h)
    (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA])
    hx.nfc hy.nfc hz.nfc h1 h2

/-- An element of K_δ(b) for b in the fragment is a fragment term shorter than b. -/
theorem good_of_mem_Kset {B : Term → Bool} {b t : Term} (hb : Frag N b) (ht : t ∈ Kset B b) :
    Frag N t ∧ t.size + 2 ≤ b.size := by
  obtain ⟨s, h1, -⟩ := occ_of_mem_Kset B hb ht
  have := h1.size_le
  simp only [size_psiL] at this
  exact ⟨(hb.of_occ h1).psiL_inv.1, this⟩

/-- Trichotomy for ψ-terms with the same subscript at length n + 1 needs linearity at length n
only. -/
theorem LinLe.triPsi (H : LinLe N n) {s : Lev} {b a : Term} (hx : Frag N (psiL s b))
    (hy : Frag N (psiL s a)) (hxm : (psiL s b).size ≤ n + 1) (hym : (psiL s a).size ≤ n + 1)
    (hba : b ≠ a) : ltAtom N (psiL s a) (psiL s b) = !ltAtom N (psiL s b) (psiL s a) := by
  have hb := hx.psiL_inv.1
  have ha := hy.psiL_inv.1
  simp only [size_psiL] at hxm hym
  have hsw := H.cmp_swap hb ha (by omega) (by omega)
  have hne' := (H.cmp_eq_iff hb ha (by omega) (by omega)).not.2 hba
  have hK1 := kGe_eq_not_kLt (atomCmp N) (psiL s a) b a fun t ht ↦
    H.cmp_swap (good_of_mem_Kset hb ht).1 ha
      (by have := (good_of_mem_Kset hb ht).2; omega) (by omega)
  have hK2 := kGe_eq_not_kLt (atomCmp N) (psiL s b) a b fun t ht ↦
    H.cmp_swap (good_of_mem_Kset ha ht).1 hb
      (by have := (good_of_mem_Kset ha ht).2; omega) (by omega)
  rw [ltAtom_psiL_psiL, ltAtom_psiL_psiL, hK1, hK2]
  have hab : (a != b) = true := by simpa using Ne.symm hba
  have hba' : (b != a) = true := by simpa using hba
  rw [hab, hba']
  simp only [ltW, hsw]
  cases hc : cmpA (atomCmp N) b a
  · simp
  · exact absurd hc hne'
  · simp

/-- Trichotomy at length n + 1 needs linearity at length n only. -/
theorem LinLe.triLe (H : LinLe N n) : TriLe N (n + 1) := by
  intro x y hx hy hxm hym hne
  rcases lt_trichotomy (lv x) (lv y) with hl | hl | hl
  · rw [(lt_of_lv hx hy hl).1, (lt_of_lv hx hy hl).2]; rfl
  · rcases same_lv hx hy hl hne with ⟨s, b, a, rfl, rfl⟩ | ⟨hx2, hy2, -⟩
    · exact H.triPsi hx.2 hy.2 hxm hym fun h ↦ hne (h ▸ rfl)
    · have hx' : L2 N x := ⟨hx, hx2⟩
      have hy' : L2 N y := ⟨hy, hy2⟩
      have key := keyLt_tri hne fun hb ↦ base_cmp hx'.base hy'.base hb
        fun b a hb' ha' eb ea hba ↦ H.triPsi hb' ha'
          (by rw [← eb]; exact le_trans (size_dagBase_le x) hxm)
          (by rw [← ea]; exact le_trans (size_dagBase_le y) hym) hba
      rw [← ltAtom_L2 hy' hx', ← ltAtom_L2 hx' hy'] at key
      cases h : ltAtom N x y <;> simp_all
  · rw [(lt_of_lv hy hx hl).1, (lt_of_lv hy hx hl).2]; rfl

/-- If γ = ψ_σ(c) < β = ψ_σ(b) holds by the second clause, then some ψ_σ(z) ⊑_σ b is not
below γ. -/
theorem LinLe.w2 (HL : LinLe N n) {s : Lev} {c b : Term} (hγ : Frag N (psiL s c))
    (hβ : Frag N (psiL s b)) (hcn : c.size ≤ n) (hbn : b.size ≤ n)
    (hbc : cmpA (atomCmp N) b c = .lt) (hK : kGe (atomCmp N) (psiL s c) [b] c = true) :
    ∃ z, OccT s.ge (psiL s z) b ∧ ltAtom N (psiL s z) (psiL s c) = false := by
  have hc := hγ.psiL_inv.1
  obtain ⟨hb, hKb⟩ := hβ.psiL_inv
  obtain ⟨t, ht, hct⟩ := (kGe_single _ _ _ _).1 hK
  rcases Kset_split _ (below_high s c) (below_low s c) hb ht with
    ⟨s', hs', hto⟩ | ⟨z, hzo, hzB⟩
  · exfalso
    have htb := (kLt_single _ _ _ _).1 hKb t
      (Kset_of_occ_high _ (below_high s b) (below_dag_high s b) hs' hb hto)
    obtain ⟨htg, hts⟩ := good_of_mem_Kset hb ht
    have hbt : cmpA (atomCmp N) b t = .lt := by
      rcases hct' : cmpA (atomCmp N) c t with _ | _ | _
      · exact HL.cmp_trans hb hc htg hbn hcn (by omega) hbc hct'
      · rw [← (HL.cmp_eq_iff hc htg hcn (by omega)).1 hct']; exact hbc
      · exact absurd hct' hct
    have hbb := HL.cmp_trans hb htg hb hbn (by omega) hbn hbt htb
    rw [cmpA_self _ _ (fun A _ ↦ atomCmp_self N A)] at hbb
    cases hbb
  · exact ⟨z, hzo, by rwa [ltW_atoms N rfl rfl] at hzB⟩

end Induction

/-! ### The inner induction on μ -/

section Inner

/-- CB(x, β) for 2|β| < k: a ψ-term ψ_σ(y) ⊑_σ b is below β = ψ_σ(b). -/
def CBk (N m k : ℕ) : Prop :=
  ∀ s y b, Frag N (psiL s b) → (psiL s b).size ≤ m → OccT s.ge (psiL s y) b →
    2 * (psiL s b).size < k → ltAtom N (psiL s y) (psiL s b) = true

/-- Sub1(x, γ, β) for |γ| + |β| < k: ψ_σ(y) ⊑_σ c and γ = ψ_σ(c) < β = ψ_σ(b) give
ψ_σ(y) < β. -/
def S1k (N m k : ℕ) : Prop :=
  ∀ s y c b, Frag N (psiL s c) → Frag N (psiL s b) → (psiL s c).size ≤ m →
    (psiL s b).size ≤ m → OccT s.ge (psiL s y) c → ltAtom N (psiL s c) (psiL s b) = true →
    (psiL s c).size + (psiL s b).size < k → ltAtom N (psiL s y) (psiL s b) = true

/-- Sub2(γ, w, β) for |γ| + |β| < k: γ = ψ_σ(c) < w = ψ_σ(z) and w ⊑_σ b give
γ < β = ψ_σ(b). -/
def S2k (N m k : ℕ) : Prop :=
  ∀ s c z b, Frag N (psiL s c) → Frag N (psiL s b) → (psiL s c).size ≤ m →
    (psiL s b).size ≤ m → OccT s.ge (psiL s z) b → ltAtom N (psiL s c) (psiL s z) = true →
    (psiL s c).size + (psiL s b).size < k → ltAtom N (psiL s c) (psiL s b) = true

/-- Tr(x, y, z) for |x| + |y| + |z| < k. -/
def Trk (N m k : ℕ) : Prop :=
  ∀ x y z, AtomP N x → AtomP N y → AtomP N z → x.size ≤ m → y.size ≤ m → z.size ≤ m →
    ltAtom N x y = true → ltAtom N y z = true → x.size + y.size + z.size < k →
    ltAtom N x z = true

/-- The four statements for μ < k. -/
structure Ik (N m k : ℕ) : Prop where
  cb : CBk N m k
  s1 : S1k N m k
  s2 : S2k N m k
  tr : Trk N m k

variable {N n m k : ℕ}

theorem ne_of_cmp_lt {x y : Term} (h : cmpA (atomCmp N) x y = .lt) : x ≠ y := by
  rintro rfl
  rw [cmpA_self _ _ (fun A _ ↦ atomCmp_self N A)] at h
  cases h

theorem cb_step (IH : Ik N m k) : CBk N m (k + 1) := by
  intro s y b hβ hβm hocc hμ
  obtain ⟨hb, hK0⟩ := hβ.psiL_inv
  have hK := (kLt_single _ _ _ _).1 hK0
  rcases Kset_reach (fun t ↦ ltW (atomCmp N) t (psiL s b))
      (below_high s b) (below_dag s b) hb hocc with
    ⟨z, hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
  · rwa [ltW_atoms N rfl rfl] at hB
  · rw [ltW_atoms N rfl rfl] at hB
    have h1 := hz.size_le
    simp only [size_psiL] at h1 hβm hμ
    exact IH.s1 s y z b (hb.of_occ hz) hβ (by simp; omega) (by simp; omega) hz' hB
      (by simp; omega)
  · have hyb : cmpA (atomCmp N) y b = .lt := hK y hy
    exact (lt_psiL_iff N s y b).2 ⟨ne_of_cmp_lt hyb,
      Or.inl ⟨hyb, (kLt_single _ _ _ _).2 fun t ht ↦ hK t (hsub t ht)⟩⟩

theorem s1_step (HL : LinLe N n) (HT : TriLe N (n + 1)) (IH : Ik N (n + 1) k) :
    S1k N (n + 1) (k + 1) := by
  intro s y c b hγ hβ hγm hβm hocc hlt hμ
  have hc := hγ.psiL_inv.1
  have hb := hβ.psiL_inv.1
  have hxo := hocc.size_le
  simp only [size_psiL] at hγm hβm hμ hxo
  obtain ⟨-, ⟨-, hK⟩ | ⟨hbc, hK⟩⟩ := (lt_psiL_iff N s c b).1 hlt
  · rw [kLt_single] at hK
    rcases Kset_reach (fun t ↦ ltW (atomCmp N) t (psiL s b))
        (below_high s b) (below_dag s b) hc hocc with
      ⟨z, hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
    · rwa [ltW_atoms N rfl rfl] at hB
    · rw [ltW_atoms N rfl rfl] at hB
      have h1 := hz.size_le
      simp only [size_psiL] at h1
      exact IH.s1 s y z b (hc.of_occ hz) hβ (by simp; omega) (by simp; omega) hz' hB
        (by simp; omega)
    · have hyb := hK y hy
      exact (lt_psiL_iff N s y b).2 ⟨ne_of_cmp_lt hyb,
        Or.inl ⟨hyb, (kLt_single _ _ _ _).2 fun t ht ↦ hK t (hsub t ht)⟩⟩
  · obtain ⟨z, hwo, hwB⟩ := HL.w2 hγ hβ (by omega) (by omega) hbc hK
    have hw : Frag N (psiL s z) := hb.of_occ hwo
    have hx : Frag N (psiL s y) := hc.of_occ hocc
    have h1 := hwo.size_le
    simp only [size_psiL] at h1
    rcases HT.eq_or_lt (AtomP.of_psiL hw) (AtomP.of_psiL hγ) (by simp; omega) (by simp; omega)
      hwB with heq | hlt'
    · have hzc : z = c := by simpa using heq
      subst hzc
      have hxt := IH.cb s y z hγ (by simp; omega) hocc (by simp; omega)
      exact IH.s2 s y z b hx hβ (by simp; omega) (by simp; omega) hwo hxt (by simp; omega)
    · have hxt := IH.s1 s y c z hγ hw (by simp; omega) (by simp; omega) hocc hlt'
        (by simp; omega)
      exact IH.s2 s y z b hx hβ (by simp; omega) (by simp; omega) hwo hxt (by simp; omega)

theorem s2_step (HL : LinLe N n) (HT : TriLe N (n + 1)) (IH : Ik N (n + 1) k) :
    S2k N (n + 1) (k + 1) := by
  intro s c z b hγ hβ hγm hβm hocc hlt hμ
  obtain ⟨hc, hKc⟩ := hγ.psiL_inv
  have hb := hβ.psiL_inv.1
  have hw : Frag N (psiL s z) := hb.of_occ hocc
  have h1 := hocc.size_le
  simp only [size_psiL] at h1 hγm hβm hμ
  have hasym : ltAtom N (psiL s z) (psiL s c) = false :=
    HT.asymm (AtomP.of_psiL hγ) (AtomP.of_psiL hw) (by simp; omega) (by simp; omega) hlt
  rcases hcmp : cmpA (atomCmp N) c b with _ | _ | _
  · -- c < b: K_β(c) < b
    refine (lt_psiL_iff N s c b).2 ⟨ne_of_cmp_lt hcmp,
      Or.inl ⟨hcmp, (kLt_single _ _ _ _).2 fun t ht ↦ ?_⟩⟩
    obtain ⟨htg, hts⟩ := good_of_mem_Kset hc ht
    rcases Kset_split _ (below_high s b) (below_low s b) hc ht with
      ⟨s', hs', hto⟩ | ⟨z', hto, htB⟩
    · -- t is the argument of a ψ-term with a higher subscript: t ∈ K_γ(c) < c < b
      have htc := (kLt_single _ _ _ _).1 hKc t
        (Kset_of_occ_high _ (below_high s c) (below_dag_high s c) hs' hc hto)
      exact HL.cmp_trans htg hc hb (by omega) (by omega) (by omega) htc hcmp
    · -- ψ_σ(z') ⊑_σ c is below β by Sub1 and Sub2
      exfalso
      rw [ltW_atoms N rfl rfl] at htB
      have hto' := hto
      have h2 := hto'.size_le
      simp only [size_psiL] at h2
      have hx := IH.s1 s z' c z hγ hw (by simp; omega) (by simp; omega) hto' hlt
        (by simp; omega)
      have hx' := IH.s2 s z' z b (hc.of_occ hto') hβ (by simp; omega) (by simp; omega) hocc hx
        (by simp; omega)
      rw [hx'] at htB
      cases htB
  · -- c = b: impossible
    exfalso
    have hcb := (HL.cmp_eq_iff hc hb (by omega) (by omega)).1 hcmp
    subst hcb
    have hK := (kLt_single _ _ _ _).1 hKc
    rcases Kset_reach (fun t ↦ ltW (atomCmp N) t (psiL s c))
        (below_high s c) (below_dag s c) hc hocc with
      ⟨z', hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
    · rw [ltW_atoms N rfl rfl, hasym] at hB
      cases hB
    · rw [ltW_atoms N rfl rfl] at hB
      have hv : Frag N (psiL s z') := hc.of_occ hz
      have h2 := hz.size_le
      simp only [size_psiL] at h2
      have hcv := IH.s2 s c z z' hγ hv (by simp; omega) (by simp; omega) hz' hlt
        (by simp; omega)
      rw [HT.asymm (AtomP.of_psiL hv) (AtomP.of_psiL hγ) (by simp; omega) (by simp; omega) hB]
        at hcv
      cases hcv
    · have hzc := hK z hy
      have h3 : ltAtom N (psiL s z) (psiL s c) = true := (lt_psiL_iff N s z c).2
        ⟨ne_of_cmp_lt hzc, Or.inl ⟨hzc, (kLt_single _ _ _ _).2 fun t ht ↦ hK t (hsub t ht)⟩⟩
      rw [hasym] at h3
      cases h3
  · -- b < c: b's ψ-term w = ψ_σ(z) ≥ γ is reached
    have hbc : cmpA (atomCmp N) b c = .lt := by
      rw [HL.cmp_swap hc hb (by omega) (by omega), hcmp]
      rfl
    refine (lt_psiL_iff N s c b).2 ⟨(ne_of_cmp_lt hbc).symm,
      Or.inr ⟨hbc, (kGe_single _ _ _ _).2 ?_⟩⟩
    rcases Kset_reach (fun t ↦ ltW (atomCmp N) t (psiL s c))
        (below_high s c) (below_dag s c) hb hocc with
      ⟨z', hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
    · rw [ltW_atoms N rfl rfl, hasym] at hB
      cases hB
    · exfalso
      rw [ltW_atoms N rfl rfl] at hB
      have hv : Frag N (psiL s z') := hb.of_occ hz
      have h2 := hz.size_le
      simp only [size_psiL] at h2
      have hcv := IH.s2 s c z z' hγ hv (by simp; omega) (by simp; omega) hz' hlt
        (by simp; omega)
      rw [HT.asymm (AtomP.of_psiL hv) (AtomP.of_psiL hγ) (by simp; omega) (by simp; omega) hB]
        at hcv
      cases hcv
    · obtain ⟨-, ⟨hcz, -⟩ | ⟨-, hK⟩⟩ := (lt_psiL_iff N s c z).1 hlt
      · exact ⟨z, hy, by rw [hcz]; simp⟩
      · obtain ⟨t, ht, hct⟩ := (kGe_single _ _ _ _).1 hK
        exact ⟨t, hsub t ht, hct⟩

theorem tr_step (HL : LinLe N n) (HT : TriLe N (n + 1)) (IH : Ik N (n + 1) k) :
    Trk N (n + 1) (k + 1) := by
  intro x y z hx hy hz hxm hym hzm h1 h2 hμ
  have l1 := lv_le_of_lt hx hy h1
  have l2 := lv_le_of_lt hy hz h2
  rcases Nat.lt_or_ge (lv x) (lv z) with hl | hl
  · exact (lt_of_lv hx hz hl).1
  by_cases hd : x.isDag = true ∨ y.isDag = true ∨ z.isDag = true
  · -- on the level of I_N with a †-term: compare the bases, which are shorter
    have hx2 : lv x = 2 := by
      rcases hd with h | h | h <;> have := lv_of_isDag h <;> omega
    have hx' : L2 N x := ⟨hx, hx2⟩
    have hy' : L2 N y := ⟨hy, by omega⟩
    have hz' : L2 N z := ⟨hz, by omega⟩
    have hsz : (dagBase x).size + (dagBase y).size + (dagBase z).size <
        x.size + y.size + z.size := by
      have := size_dagBase_le x
      have := size_dagBase_le y
      have := size_dagBase_le z
      rcases hd with h | h | h <;> have := size_dagBase_lt h <;> omega
    refine (ltAtom_L2 hx' hz').2 (keyLt_trans (fun hb1 hb2 ↦ ?_) ((ltAtom_L2 hx' hy').1 h1)
      ((ltAtom_L2 hy' hz').1 h2))
    refine base_trans hx'.base hy'.base hz'.base
      (fun b a c hb ha hc eb ea ec l1 l2 ↦ ?_) hb1 hb2
    have e1 := size_dagBase_le x
    have e2 := size_dagBase_le y
    have e3 := size_dagBase_le z
    rw [eb] at e1 hsz
    rw [ea] at e2 hsz
    rw [ec] at e3 hsz
    exact IH.tr _ _ _ (AtomP.of_psiL hb) (AtomP.of_psiL ha) (AtomP.of_psiL hc) (by omega)
      (by omega) (by omega) l1 l2 (by omega)
  have hnd : ∀ {u v : Term}, (u = x ∨ u = y) → (v = y ∨ v = z) →
      ¬ (lv u = 2 ∧ lv v = 2 ∧ (u.isDag = true ∨ v.isDag = true)) := by
    rintro u v hu hv ⟨-, -, h | h⟩
    · rcases hu with rfl | rfl
      · exact hd (Or.inl h)
      · exact hd (Or.inr (Or.inl h))
    · rcases hv with rfl | rfl
      · exact hd (Or.inr (Or.inl h))
      · exact hd (Or.inr (Or.inr h))
  obtain ⟨s, c, b, rfl, rfl⟩ := (same_lv hx hy (by omega) (fun h ↦ by subst h; simp at h1))
    |>.resolve_right (hnd (Or.inl rfl) (Or.inl rfl))
  obtain ⟨s', b', a, hbb, rfl⟩ := (same_lv hy hz (by omega) (fun h ↦ by subst h; simp at h2))
    |>.resolve_right (hnd (Or.inr rfl) (Or.inr rfl))
  obtain ⟨rfl, rfl⟩ : s = s' ∧ b = b' := by
    simp only [Term.psi.injEq] at hbb
    exact ⟨Lev.term_injective hbb.1, hbb.2.2⟩
  have hγ := hx.2
  have hβ := hy.2
  have hα := hz.2
  have hc := hγ.psiL_inv.1
  have hb := hβ.psiL_inv.1
  have ha := hα.psiL_inv.1
  simp only [size_psiL] at hxm hym hzm hμ
  obtain ⟨-, hγ1 | ⟨hbc, hK⟩⟩ := (lt_psiL_iff N s c b).1 h1
  · obtain ⟨-, hβ1 | ⟨hab, hK⟩⟩ := (lt_psiL_iff N s b a).1 h2
    · -- both by the first clause
      have hca := HL.cmp_trans hc hb ha (by omega) (by omega) (by omega) hγ1.1 hβ1.1
      refine (lt_psiL_iff N s c a).2 ⟨ne_of_cmp_lt hca,
        Or.inl ⟨hca, (kLt_single _ _ _ _).2 fun t ht ↦ ?_⟩⟩
      have ht' : t ∈ Kset (fun y ↦ ltW (atomCmp N) y (psiL s b)) c :=
        Kset_anti (fun y ↦ ltW (atomCmp N) y (psiL s b)) (fun y ↦ ltW (atomCmp N) y (psiL s a))
          hc (fun v hv hva hB ↦ by
            rw [ltW_atoms N hva rfl] at hB ⊢
            have := hv.size_le
            exact IH.tr _ _ _ ⟨hva, hc.of_occ hv⟩ hy hz (by omega)
              (by simp; omega) (by simp; omega) hB h2 (by simp; omega)) t ht
      have htb := (kLt_single _ _ _ _).1 hγ1.2 t ht'
      have hgood := good_of_mem_Kset hc ht'
      exact HL.cmp_trans hgood.1 hb ha (by omega) (by omega) (by omega) htb hβ1.1
    · -- β < α by the second clause: β ≤ p ⊑_σ a
      obtain ⟨p, hpo, hpB⟩ := HL.w2 hβ hα (by omega) (by omega) hab hK
      have hw := ha.of_occ hpo
      have h3 := hpo.size_le
      simp only [size_psiL] at h3
      have hγw : ltAtom N (psiL s c) (psiL s p) = true := by
        rcases HT.eq_or_lt (AtomP.of_psiL hw) hy (by simp; omega) (by simp; omega) hpB with
          heq | hlt
        · rw [heq]; exact h1
        · exact IH.tr _ _ _ hx hy (AtomP.of_psiL hw) (by simp; omega) (by simp; omega)
            (by simp; omega) h1 hlt (by simp; omega)
      exact IH.s2 s c p a hγ hα (by simp; omega) (by simp; omega) hpo hγw (by simp; omega)
  · -- γ < β by the second clause: γ ≤ p ⊑_σ b
    obtain ⟨p, hpo, hpB⟩ := HL.w2 hγ hβ (by omega) (by omega) hbc hK
    have hw := hb.of_occ hpo
    have h3 := hpo.size_le
    simp only [size_psiL] at h3
    have hpα := IH.s1 s p b a hβ hα (by simp; omega) (by simp; omega) hpo h2 (by simp; omega)
    rcases HT.eq_or_lt (AtomP.of_psiL hw) hx (by simp; omega) (by simp; omega) hpB with
      heq | hlt
    · rw [← heq]; exact hpα
    · exact IH.tr _ _ _ hx (AtomP.of_psiL hw) hz (by simp; omega) (by simp; omega)
        (by simp; omega) hlt hpα (by simp; omega)

theorem ik_all (HL : LinLe N n) : ∀ k, Ik N (n + 1) k
  | 0 => ⟨fun _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | k + 1 =>
    have IH := ik_all HL k
    ⟨cb_step IH, s1_step HL HL.triLe IH, s2_step HL HL.triLe IH, tr_step HL HL.triLe IH⟩

theorem LinLe.succ (HL : LinLe N n) : LinLe N (n + 1) where
  tri := HL.triLe
  trans hx hy hz hxm hym hzm h1 h2 :=
    (ik_all HL _).tr _ _ _ hx hy hz hxm hym hzm h1 h2 (Nat.lt_succ_self _)

theorem linLe_all (N : ℕ) : ∀ n, LinLe N n
  | 0 => ⟨fun {x} _ _ hxm _ _ ↦ absurd hxm (by have := size_pos x; omega),
      fun {x} _ _ _ hxm _ _ _ _ ↦ absurd hxm (by have := size_pos x; omega)⟩
  | n + 1 => (linLe_all N n).succ

end Inner

/-! ### Lemma 3.37 on the fragment -/

section Main

variable (N : ℕ)

/-- Lemma 3.37 on the fragment: the order of atoms is linear on any finite set of atoms of
the fragment. -/
theorem isLinOn_Frag {S : Finset Term} (hS : ∀ A ∈ S, A.isAtom = true ∧ Frag N A) :
    IsLinOn (atomCmp N) S :=
  (linLe_all N (S.sup size)).isLinOn fun A hA ↦ ⟨hS A hA, Finset.le_sup (f := size) hA⟩

variable {N}

/-- Trichotomy and asymmetry on the atoms of the fragment. -/
theorem ltAtom_tri_Frag {x y : Term} (hx : AtomP N x) (hy : AtomP N y) (hne : x ≠ y) :
    ltAtom N y x = !ltAtom N x y :=
  (linLe_all N (max x.size y.size)).tri hx hy (le_max_left _ _) (le_max_right _ _) hne

/-- Transitivity on the atoms of the fragment. -/
theorem ltAtom_trans_Frag {x y z : Term} (hx : AtomP N x) (hy : AtomP N y) (hz : AtomP N z)
    (h1 : ltAtom N x y = true) (h2 : ltAtom N y z = true) : ltAtom N x z = true :=
  (linLe_all N (max x.size (max y.size z.size))).trans hx hy hz (by omega) (by omega)
    (by omega) h1 h2

/-- The comparison of terms of the fragment is antisymmetric. -/
theorem cmpOT_swap_Frag {x y : Term} (hx : Frag N x) (hy : Frag N y) :
    cmpOT N y x = (cmpOT N x y).swap :=
  (linLe_all N (max x.size y.size)).cmp_swap hx hy (le_max_left _ _) (le_max_right _ _)

/-- Two terms of the fragment are equal iff they compare equal. -/
theorem cmpOT_eq_iff_Frag {x y : Term} (hx : Frag N x) (hy : Frag N y) :
    cmpOT N x y = .eq ↔ x = y :=
  (linLe_all N (max x.size y.size)).cmp_eq_iff hx hy (le_max_left _ _) (le_max_right _ _)

/-- The comparison of terms of the fragment is transitive. -/
theorem cmpOT_trans_Frag {x y z : Term} (hx : Frag N x) (hy : Frag N y) (hz : Frag N z)
    (h1 : cmpOT N x y = .lt) (h2 : cmpOT N y z = .lt) : cmpOT N x z = .lt :=
  (linLe_all N (max x.size (max y.size z.size))).cmp_trans hx hy hz (by omega) (by omega)
    (by omega) h1 h2

end Main

/-! ### The fragment of OT(I_N) -/

section OT

variable {N : ℕ}

/-- x is built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N} (with no finite function) and †. -/
def InFrag : Term → Prop
  | .zero => True
  | .Omega => True
  | .IN => True
  | .add a b => InFrag a ∧ InFrag b
  | .phi a b => InFrag a ∧ InFrag b
  | .psi σ f a => (σ = .Omega ∨ σ = .IN) ∧ f = .nil ∧ InFrag a
  | .dag _ a => InFrag a
  | _ => False

theorem InFrag.marker_eq : ∀ {x : Term}, InFrag x → marker x = none
  | .zero, _ => by simp [marker]
  | .Omega, _ => by simp [marker]
  | .IN, _ => by simp [marker]
  | .add _ _, _ => by simp [marker]
  | .phi _ _, _ => by simp [marker]
  | .psi _ _ _, h => by
    rcases h.1 with rfl | rfl <;> simp [marker]
  | .dag _ _, h => by
    simp only [marker]
    exact InFrag.marker_eq (x := _) h

theorem nfc_phi_of_phiOK {b c : Term} (h : phiOK (atomCmp N) b c = true) :
    ¬(c = .zero ∧ b.isAtom) ∧ phiArgOK (cmpA (atomCmp N)) b c := by
  cases c <;> simp_all [phiOK, phiArgOK, isAtom]

/-- Every term of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N} and † is in the fragment. -/
theorem Frag_of_inOTF : ∀ (n : ℕ) (x : Term), InFrag x → inOTF N n x = true → Frag N x
  | 0, _, _, h => by simp [inOTF] at h
  | _ + 1, .zero, _, _ => trivial
  | _ + 1, .Omega, _, _ => trivial
  | _ + 1, .IN, _, _ => trivial
  | n + 1, .add a b, hf, h => by
    simp only [inOTF, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have ha := Frag_of_inOTF n a hf.1 h4
    have hb := Frag_of_inOTF n b hf.2 h5
    exact ⟨⟨h1, ha.nfc, hb.nfc, h2, h3⟩, ha, hb⟩
  | n + 1, .phi b c, hf, h => by
    simp only [inOTF, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
    have hb := Frag_of_inOTF n b hf.1 h1
    have hc := Frag_of_inOTF n c hf.2 h2
    have := nfc_phi_of_phiOK h3
    exact ⟨⟨hb.nfc, hc.nfc, this.1, this.2⟩, hb, hc⟩
  | n + 1, .psi σ f a, hf, h => by
    obtain ⟨hσ, rfl, ha⟩ := hf
    rcases hσ with rfl | rfl
    · simp only [inOTF, marker, Option.isSome_none, Bool.false_eq_true, if_false,
        Bool.and_eq_true] at h
      exact ⟨⟨.W, rfl⟩, rfl, Frag_of_inOTF n a ha h.1, h.2⟩
    · simp only [inOTF, marker, Option.isSome_none, Bool.false_eq_true, if_false,
        Bool.and_eq_true] at h
      exact ⟨⟨.I, rfl⟩, rfl, Frag_of_inOTF n a ha h.1, h.2⟩
  | n + 1, .dag j y, hf, h => by
    have hm : marker y = none := InFrag.marker_eq hf
    simp only [inOTF, marker, hm, Option.isSome_none, Bool.false_eq_true, if_false,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hj, h⟩ := h
    rcases h with ⟨rfl, hjN⟩ | ⟨hy, h⟩
    · exact ⟨hj, hjN, trivial⟩
    · have hY := Frag_of_inOTF n y hf hy
      refine ⟨hj, ?_, hY⟩
      cases y with
      | psi σ f a =>
        obtain ⟨⟨s, rfl⟩, rfl, -, -⟩ := hY
        cases s <;> simp_all [isPsi, lstLevel, sstLevel, chainEnd, dl, Lev.term]
      | dag i z => simp_all [isPsi, sstLevel, dl]
      | _ => simp_all [isPsi, lstLevel, sstLevel, Frag]

theorem Frag_of_inOT {x : Term} (hf : InFrag x) (h : inOT N x = true) : Frag N x :=
  Frag_of_inOTF _ x hf h

/-- Lemma 3.37 on the terms of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N} and †: the order
of atoms is linear on any finite set of such atoms. -/
theorem isLinOn_inOT_frag (N : ℕ) {S : Finset Term}
    (hS : ∀ A ∈ S, A.isAtom = true ∧ InFrag A ∧ inOT N A = true) :
    IsLinOn (atomCmp N) S :=
  isLinOn_Frag N fun A hA ↦ ⟨(hS A hA).1, Frag_of_inOT (hS A hA).2.1 (hS A hA).2.2⟩

end OT

end Term

end PiNColl
