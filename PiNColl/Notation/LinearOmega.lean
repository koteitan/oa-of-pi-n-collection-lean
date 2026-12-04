import PiNColl.Notation.Linear

/-!
# Lemma 3.37 on the Ω-fragment

The Ω-fragment consists of the terms built from 0, Ω, +, φ and ψ_Ω. `Term.OTW N x` states that x
is such a term and satisfies the conditions of Definition 3.31 that concern it: the normal form
conditions and K_α(a) < a for α = ψ_Ω(a). On this fragment the order of Definition 3.35 uses
only the cases 1, 5(a) and 5(b):

  ψ_Ω(b) < Ω,  and  ψ_Ω(b) < ψ_Ω(a) ⇔ (b < a ∧ K_α(b) < a) ∨ (a < b ∧ b ≤ K_β(a)).

This file proves that < is a strict linear order on the atoms of the fragment.

The proof is by induction on the largest length n. Trichotomy and asymmetry at length n need
linearity below n only. Transitivity at length n is proved together with three lemmas, by
induction on a measure μ (|x| is the length of x, and "x ⊑ c" means that the ψ-term x occurs
in c):

* CB(x, β), μ = 2|β|: x ⊑ b ⇒ x < β, for β = ψ_Ω(b);
* Sub1(x, γ, β), μ = |γ| + |β|: x ⊑ c and γ < β ⇒ x < β, for γ = ψ_Ω(c);
* Sub2(γ, w, β), μ = |γ| + |β|: γ < w and w ⊑ b ⇒ γ < β, for β = ψ_Ω(b);
* Tr(γ, β, α), μ = |γ| + |β| + |α|: γ < β < α ⇒ γ < α.

Each of them uses the others only with a smaller μ.
-/

namespace PiNColl

namespace Term

/-- ψ_Ω(a). -/
abbrev psiW (a : Term) : Term := .psi .Omega .nil a

/-! ### The fragment -/

section Frag

variable (N : ℕ)

/-- x is in the Ω-fragment of OT(I_N). -/
def OTW : Term → Prop
  | .zero => True
  | .Omega => True
  | .add a b => (Term.add a b).NFc (cmpA (atomCmp N)) ∧ OTW a ∧ OTW b
  | .phi a b => (Term.phi a b).NFc (cmpA (atomCmp N)) ∧ OTW a ∧ OTW b
  | .psi .Omega .nil a => OTW a ∧ kLt (atomCmp N) (psiW a) [a] a = true
  | _ => False

variable {N}

theorem OTW.nfc {x : Term} (h : OTW N x) : x.NFc (cmpA (atomCmp N)) := by
  match x, h with
  | .zero, _ => trivial
  | .Omega, _ => trivial
  | .add _ _, h => exact h.1
  | .phi _ _, h => exact h.1
  | .psi .Omega .nil _, _ => trivial

theorem OTW.psi_inv {σ : Term} {f : FTerm} {a : Term} (h : OTW N (.psi σ f a)) :
    σ = .Omega ∧ f = .nil ∧ OTW N a ∧ kLt (atomCmp N) (psiW a) [a] a = true := by
  match σ, f, h with
  | .Omega, .nil, h => exact ⟨rfl, rfl, h⟩

/-- An atom of the fragment is Ω or ψ_Ω(a). -/
theorem OTW.atom_cases {x : Term} (h : OTW N x) (hx : x.isAtom) :
    x = .Omega ∨ ∃ a, x = psiW a ∧ OTW N a ∧ kLt (atomCmp N) (psiW a) [a] a = true := by
  match x, h, hx with
  | .Omega, _, _ => exact Or.inl rfl
  | .psi .Omega .nil a, h, _ => exact Or.inr ⟨a, rfl, h⟩

end Frag

/-! ### Occurrence of subterms -/

/-- x occurs in c, through +, φ and ψ-arguments. -/
inductive Occ (x : Term) : Term → Prop
  | refl : Occ x x
  | addL {a b : Term} : Occ x a → Occ x (.add a b)
  | addR {a b : Term} : Occ x b → Occ x (.add a b)
  | phiL {a b : Term} : Occ x a → Occ x (.phi a b)
  | phiR {a b : Term} : Occ x b → Occ x (.phi a b)
  | psiA {σ : Term} {f : FTerm} {a : Term} : Occ x a → Occ x (.psi σ f a)

theorem Occ.size_le {x c : Term} (h : Occ x c) : x.size ≤ c.size := by
  induction h <;> (try simp only [size]) <;> omega

theorem Occ.trans {x y z : Term} (h1 : Occ x y) (h2 : Occ y z) : Occ x z := by
  induction h2 with
  | refl => exact h1
  | addL _ ih => exact .addL ih
  | addR _ ih => exact .addR ih
  | phiL _ ih => exact .phiL ih
  | phiR _ ih => exact .phiR ih
  | psiA _ ih => exact .psiA ih

/-- x ⊑ ψ_σ^f(a) for x ⊑ a, with a smaller length. -/
theorem Occ.size_lt_psi {x σ : Term} {f : FTerm} {a : Term} (h : Occ x a) :
    x.size < (Term.psi σ f a).size := by
  have := h.size_le
  simp only [size]
  omega

theorem OTW.of_occ {N : ℕ} {x c : Term} (hc : OTW N c) (h : Occ x c) : OTW N x := by
  induction h with
  | refl => exact hc
  | addL _ ih => exact ih hc.2.1
  | addR _ ih => exact ih hc.2.2
  | phiL _ ih => exact ih hc.2.1
  | phiR _ ih => exact ih hc.2.2
  | psiA _ ih => exact ih (OTW.psi_inv hc).2.2.1

theorem occ_of_mem_atoms {A : Term} : ∀ {c : Term}, A ∈ c.atoms → Occ A c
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

/-! ### K_X on the fragment -/

section K

variable {N : ℕ} (B : Term → Bool)

@[simp] theorem Kset_psiW (a : Term) :
    Kset B (psiW a) = if B (psiW a) then [] else a :: Kset B a := by
  simp [Kset, KsetF]

/-- t ∈ K_X(c) comes from a ψ-term ψ_Ω(t) ⊑ c not below X. -/
theorem occ_of_mem_Kset {t : Term} : ∀ {c : Term}, OTW N c → t ∈ Kset B c →
    Occ (psiW t) c ∧ B (psiW t) = false
  | .zero, _, h => by simp [Kset] at h
  | .Omega, _, h => by simp [Kset] at h
  | .add a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := occ_of_mem_Kset hc.2.1 h; exact ⟨.addL h1, h2⟩
    · obtain ⟨h1, h2⟩ := occ_of_mem_Kset hc.2.2 h; exact ⟨.addR h1, h2⟩
  | .phi a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := occ_of_mem_Kset hc.2.1 h; exact ⟨.phiL h1, h2⟩
    · obtain ⟨h1, h2⟩ := occ_of_mem_Kset hc.2.2 h; exact ⟨.phiR h1, h2⟩
  | .psi .Omega .nil a, hc, h => by
    rw [Kset_psiW] at h
    by_cases hB : B (psiW a) = true
    · simp [hB] at h
    · simp only [hB, Bool.false_eq_true, if_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨.refl, by simpa using hB⟩
      · obtain ⟨h1, h2⟩ := occ_of_mem_Kset hc.1 h; exact ⟨.psiA h1, h2⟩

/-- A ψ-term ψ_Ω(y) ⊑ c either lies in (or is) a ψ-term ψ_Ω(z) ⊑ c below X, or is reached by
K_X(c): y ∈ K_X(c) and K_X(y) ⊆ K_X(c). -/
theorem Kset_reach {y : Term} : ∀ {c : Term}, OTW N c → Occ (psiW y) c →
    (∃ z, Occ (psiW z) c ∧ B (psiW z) = true ∧ (z = y ∨ Occ (psiW y) z)) ∨
      (B (psiW y) = false ∧ y ∈ Kset B c ∧ ∀ t ∈ Kset B y, t ∈ Kset B c)
  | _, _, .refl => by
    by_cases hB : B (psiW y) = true
    · exact Or.inl ⟨y, .refl, hB, Or.inl rfl⟩
    · exact Or.inr ⟨by simpa using hB, by simp [hB], fun t ht ↦ by simp [hB, ht]⟩
  | .add a b, hc, .addL h => by
    rcases Kset_reach hc.2.1 h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .addL h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .add a b, hc, .addR h => by
    rcases Kset_reach hc.2.2 h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .addR h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .phi a b, hc, .phiL h => by
    rcases Kset_reach hc.2.1 h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .phiL h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .phi a b, hc, .phiR h => by
    rcases Kset_reach hc.2.2 h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .phiR h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .psi σ f a, hc, .psiA h => by
    obtain ⟨rfl, rfl, ha, -⟩ := OTW.psi_inv hc
    by_cases hB : B (psiW a) = true
    · exact Or.inl ⟨a, .refl, hB, Or.inr h⟩
    · rcases Kset_reach ha h with ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨z, .psiA h1, h2, h3⟩
      · exact Or.inr ⟨h1, by simp [hB, h2], fun t ht ↦ by simp [hB, h3 t ht]⟩

/-- K_X(c) is antitone in X: if every ψ-term of c below X is below X', then
K_{X'}(c) ⊆ K_X(c). -/
theorem Kset_anti (B' : Term → Bool) : ∀ {c : Term}, OTW N c →
    (∀ z, Occ (psiW z) c → B (psiW z) = true → B' (psiW z) = true) →
    ∀ t ∈ Kset B' c, t ∈ Kset B c
  | .zero, _, _, t, ht => by simp [Kset] at ht
  | .Omega, _, _, t, ht => by simp [Kset] at ht
  | .add a b, hc, hB, t, ht => by
    simp only [Kset, List.mem_append] at ht ⊢
    exact ht.imp (Kset_anti B' hc.2.1 (fun z hz ↦ hB z (.addL hz)) t)
      (Kset_anti B' hc.2.2 (fun z hz ↦ hB z (.addR hz)) t)
  | .phi a b, hc, hB, t, ht => by
    simp only [Kset, List.mem_append] at ht ⊢
    exact ht.imp (Kset_anti B' hc.2.1 (fun z hz ↦ hB z (.phiL hz)) t)
      (Kset_anti B' hc.2.2 (fun z hz ↦ hB z (.phiR hz)) t)
  | .psi .Omega .nil a, hc, hB, t, ht => by
    rw [Kset_psiW] at ht ⊢
    by_cases hB' : B' (psiW a) = true
    · simp [hB'] at ht
    · have hBa : B (psiW a) = false := by
        by_contra h
        exact hB' (hB a .refl (by simpa using h))
      simp only [hB', Bool.false_eq_true, if_false, List.mem_cons] at ht
      simp only [hBa, Bool.false_eq_true, if_false, List.mem_cons]
      exact ht.imp id (Kset_anti B' hc.1 (fun z hz ↦ hB z (.psiA hz)) t)

end K

/-! ### The order on the fragment -/

section Eval

variable (N : ℕ)

theorem outerMarker_psiW (a : Term) : outerMarker (psiW a) = none := by
  unfold outerMarker
  split <;> simp_all [marker]

theorem outerMarker_Omega : outerMarker .Omega = none := by
  unfold outerMarker
  split <;> simp_all [marker]

@[simp] theorem decomp_psiW (a : Term) : decomp (psiW a) = none := by
  simp [decomp, outerMarker_psiW, chainEnd]

@[simp] theorem decomp_Omega : decomp .Omega = none := by
  simp [decomp, outerMarker_Omega, chainEnd]

theorem atomCmp_lt {x y : Term} (hne : x ≠ y) (h : ltAtom N x y = true) :
    atomCmp N x y = .lt := by
  simp [atomCmp, atomCmpOf, hne, h]

theorem atomCmp_gt {x y : Term} (hne : x ≠ y) (h : ltAtom N x y = false) :
    atomCmp N x y = .gt := by
  simp [atomCmp, atomCmpOf, hne, h]

theorem psiW_ne_Omega (a : Term) : psiW a ≠ .Omega := by simp

@[simp] theorem ltAtom_Omega_psiW (a : Term) : ltAtom N .Omega (psiW a) = false := by
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd]

@[simp] theorem ltAtom_psiW_Omega (a : Term) : ltAtom N (psiW a) .Omega = true :=
  ltAtom_psi_sub N _ _ a

theorem kLt_Omega_cons (ac : Term → Term → Ordering) (δ : Term) (xs : List Term) (a : Term) :
    kLt ac δ (.Omega :: xs) a = kLt ac δ xs a := by
  simp [kLt, Kset]

theorem kGe_Omega_cons (ac : Term → Term → Ordering) (δ : Term) (xs : List Term) (b : Term) :
    kGe ac δ (.Omega :: xs) b = kGe ac δ xs b := by
  simp [kGe, Kset]

theorem lxLt_nil (ac : Term → Term → Ordering) (L : Term) : lxLt ac L [] [] = false := by
  simp [lxLt, lxF, diffKey]

/-- Definition 3.35(5b) on the fragment. -/
theorem ltAtom_psiW_psiW (b a : Term) :
    ltAtom N (psiW b) (psiW a) =
      (b != a && ((ltW (atomCmp N) b a && kLt (atomCmp N) (psiW a) [b] a) ||
        (ltW (atomCmp N) a b && kGe (atomCmp N) (psiW b) [a] b))) := by
  rw [ltAtom_eq]
  by_cases hba : b = a
  · subst hba; simp
  have h1 : (psiW b == psiW a) = false := by simpa using hba
  have hW : cmpA (atomCmp N) .Omega (psiW a) = .gt := by
    rw [cmpA_atom_atom (by rfl) (by rfl)]
    exact atomCmp_gt N (psiW_ne_Omega a).symm (ltAtom_Omega_psiW N a)
  have hbW : cmpA (atomCmp N) (psiW b) .Omega = .lt := by
    rw [cmpA_atom_atom (by rfl) (by rfl)]
    exact atomCmp_lt N (psiW_ne_Omega b) (ltAtom_psiW_Omega N b)
  have hWW : cmpA (atomCmp N) .Omega .Omega = .eq := cmpA_self _ _ (fun A _ ↦ atomCmp_self N A)
  simp only [h1, ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6,
    case7, case8, layerOf, decomp_psiW, isStT, marker, chainEnd, leW, ltW, hW, hbW, hWW,
    kLt_Omega_cons, kGe_Omega_cons, FTerm.fld, FTerm.toList, lxLt_nil]
  have hba' : (b == a) = false := beq_false_of_ne hba
  simp [hba', hba]

end Eval

/-! ### Unfolding the comparisons -/

section Unfold

variable (N : ℕ)

@[simp] theorem size_psiW (a : Term) : (psiW a).size = a.size + 2 := by
  simp [size, FTerm.size]
  omega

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

theorem lt_psiW_iff (b a : Term) : ltAtom N (psiW b) (psiW a) = true ↔
    b ≠ a ∧ ((cmpA (atomCmp N) b a = .lt ∧ kLt (atomCmp N) (psiW a) [b] a = true) ∨
      (cmpA (atomCmp N) a b = .lt ∧ kGe (atomCmp N) (psiW b) [a] b = true)) := by
  rw [ltAtom_psiW_psiW]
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

/-! ### The induction -/

section Induction

/-- An atom of the fragment. -/
def AtomW (N : ℕ) (x : Term) : Prop := x.isAtom = true ∧ OTW N x

theorem AtomW.psiW {N : ℕ} {a : Term} (h : OTW N (psiW a)) : AtomW N (psiW a) := ⟨rfl, h⟩

/-- < is a strict linear order on the atoms of the fragment of length at most n. -/
structure LinLe (N n : ℕ) : Prop where
  tri : ∀ {x y : Term}, AtomW N x → AtomW N y → x.size ≤ n → y.size ≤ n → x ≠ y →
    ltAtom N y x = !ltAtom N x y
  trans : ∀ {x y z : Term}, AtomW N x → AtomW N y → AtomW N z → x.size ≤ n → y.size ≤ n →
    z.size ≤ n → ltAtom N x y = true → ltAtom N y z = true → ltAtom N x z = true

/-- Trichotomy and asymmetry on the atoms of the fragment of length at most m. -/
def TriLe (N m : ℕ) : Prop :=
  ∀ {x y : Term}, AtomW N x → AtomW N y → x.size ≤ m → y.size ≤ m → x ≠ y →
    ltAtom N y x = !ltAtom N x y

variable {N n m : ℕ}

theorem TriLe.asymm (H : TriLe N m) {x y : Term} (hx : AtomW N x) (hy : AtomW N y)
    (hxm : x.size ≤ m) (hym : y.size ≤ m) (h : ltAtom N x y = true) : ltAtom N y x = false := by
  by_cases he : x = y
  · subst he; simp at h
  · rw [H hx hy hxm hym he, h]; rfl

theorem TriLe.eq_or_lt (H : TriLe N m) {x y : Term} (hx : AtomW N x) (hy : AtomW N y)
    (hxm : x.size ≤ m) (hym : y.size ≤ m) (h : ltAtom N x y = false) :
    x = y ∨ ltAtom N y x = true := by
  by_cases he : x = y
  · exact Or.inl he
  · rw [H hx hy hxm hym he, h]; exact Or.inr rfl

theorem LinLe.isLinOn (H : LinLe N n) {S : Finset Term}
    (hS : ∀ A ∈ S, AtomW N A ∧ A.size ≤ n) : IsLinOn (atomCmp N) S where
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

theorem mem_atoms_good {x A : Term} (hx : OTW N x) (hxn : x.size ≤ n) (hA : A ∈ x.atoms) :
    AtomW N A ∧ A.size ≤ n :=
  ⟨⟨isAtom_of_mem_atoms hA, hx.of_occ (occ_of_mem_atoms hA)⟩,
    le_trans (occ_of_mem_atoms hA).size_le hxn⟩

theorem LinLe.cmp_swap (H : LinLe N n) {x y : Term} (hx : OTW N x) (hy : OTW N y)
    (hxn : x.size ≤ n) (hyn : y.size ≤ n) :
    cmpA (atomCmp N) y x = (cmpA (atomCmp N) x y).swap :=
  cmpA_swap (S := (x.atoms ++ y.atoms).toFinset)
    (H.isLinOn fun A hA ↦ by
      rcases List.mem_append.1 (List.mem_toFinset.1 hA) with h | h
      exacts [mem_atoms_good hx hxn h, mem_atoms_good hy hyn h])
    (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA]) hx.nfc hy.nfc

theorem LinLe.cmp_eq_iff (H : LinLe N n) {x y : Term} (hx : OTW N x) (hy : OTW N y)
    (hxn : x.size ≤ n) (hyn : y.size ≤ n) : cmpA (atomCmp N) x y = .eq ↔ x = y :=
  cmpA_eq_iff (S := (x.atoms ++ y.atoms).toFinset)
    (H.isLinOn fun A hA ↦ by
      rcases List.mem_append.1 (List.mem_toFinset.1 hA) with h | h
      exacts [mem_atoms_good hx hxn h, mem_atoms_good hy hyn h])
    (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA]) hx.nfc

theorem LinLe.cmp_trans (H : LinLe N n) {x y z : Term} (hx : OTW N x) (hy : OTW N y)
    (hz : OTW N z) (hxn : x.size ≤ n) (hyn : y.size ≤ n) (hzn : z.size ≤ n)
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
theorem good_of_mem_Kset {B : Term → Bool} {b t : Term} (hb : OTW N b) (ht : t ∈ Kset B b) :
    OTW N t ∧ t.size + 2 ≤ b.size := by
  obtain ⟨h1, -⟩ := occ_of_mem_Kset B hb ht
  have := h1.size_le
  simp only [size_psiW] at this
  exact ⟨(OTW.psi_inv (hb.of_occ h1)).2.2.1, this⟩

/-- Trichotomy at length n + 1 needs linearity at length n only. -/
theorem LinLe.triLe (H : LinLe N n) : TriLe N (n + 1) := by
  intro x y hx hy hxm hym hne
  rcases hx.2.atom_cases hx.1 with rfl | ⟨b, rfl, hb, -⟩ <;>
    rcases hy.2.atom_cases hy.1 with rfl | ⟨a, rfl, ha, -⟩
  · exact absurd rfl hne
  · simp
  · simp
  · have hba : b ≠ a := fun h ↦ hne (h ▸ rfl)
    simp only [size_psiW] at hxm hym
    have hsw := H.cmp_swap hb ha (by omega) (by omega)
    have hne' := (H.cmp_eq_iff hb ha (by omega) (by omega)).not.2 hba
    have hK1 := kGe_eq_not_kLt (atomCmp N) (psiW a) b a fun t ht ↦
      H.cmp_swap (good_of_mem_Kset hb ht).1 ha
        (by have := (good_of_mem_Kset hb ht).2; omega) (by omega)
    have hK2 := kGe_eq_not_kLt (atomCmp N) (psiW b) a b fun t ht ↦
      H.cmp_swap (good_of_mem_Kset ha ht).1 hb
        (by have := (good_of_mem_Kset ha ht).2; omega) (by omega)
    rw [ltAtom_psiW_psiW, ltAtom_psiW_psiW, hK1, hK2]
    have hab : (a != b) = true := by simpa using Ne.symm hba
    have hba' : (b != a) = true := by simpa using hba
    rw [hab, hba']
    simp only [ltW, hsw]
    cases hc : cmpA (atomCmp N) b a
    · simp
    · exact absurd hc hne'
    · simp

end Induction

/-! ### The inner induction on μ -/

section Inner

/-- CB(x, β) for 2|β| < k: a ψ-term ψ_Ω(y) ⊑ b is below β = ψ_Ω(b). -/
def CBk (N m k : ℕ) : Prop :=
  ∀ y b, OTW N (psiW b) → (psiW b).size ≤ m → Occ (psiW y) b → 2 * (psiW b).size < k →
    ltAtom N (psiW y) (psiW b) = true

/-- Sub1(x, γ, β) for |γ| + |β| < k: ψ_Ω(y) ⊑ c and γ = ψ_Ω(c) < β give ψ_Ω(y) < β. -/
def S1k (N m k : ℕ) : Prop :=
  ∀ y c b, OTW N (psiW c) → OTW N (psiW b) → (psiW c).size ≤ m → (psiW b).size ≤ m →
    Occ (psiW y) c → ltAtom N (psiW c) (psiW b) = true →
    (psiW c).size + (psiW b).size < k → ltAtom N (psiW y) (psiW b) = true

/-- Sub2(γ, w, β) for |γ| + |β| < k: γ < w = ψ_Ω(z) and w ⊑ b give γ < β = ψ_Ω(b). -/
def S2k (N m k : ℕ) : Prop :=
  ∀ c z b, OTW N (psiW c) → OTW N (psiW b) → (psiW c).size ≤ m → (psiW b).size ≤ m →
    Occ (psiW z) b → ltAtom N (psiW c) (psiW z) = true →
    (psiW c).size + (psiW b).size < k → ltAtom N (psiW c) (psiW b) = true

/-- Tr(x, y, z) for |x| + |y| + |z| < k. -/
def Trk (N m k : ℕ) : Prop :=
  ∀ x y z, AtomW N x → AtomW N y → AtomW N z → x.size ≤ m → y.size ≤ m → z.size ≤ m →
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
  intro y b hβ hβm hocc hμ
  have hb := (OTW.psi_inv hβ).2.2.1
  have hK := (kLt_single _ _ _ _).1 (OTW.psi_inv hβ).2.2.2
  rcases Kset_reach (fun t ↦ ltW (atomCmp N) t (psiW b)) hb hocc with
    ⟨z, hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
  · rwa [ltW_atoms N rfl rfl] at hB
  · rw [ltW_atoms N rfl rfl] at hB
    have h1 := hz.size_le
    simp only [size_psiW] at h1 hβm hμ
    exact IH.s1 y z b (hb.of_occ hz) hβ (by simp; omega) (by simp; omega) hz' hB
      (by simp; omega)
  · have hyb : cmpA (atomCmp N) y b = .lt := hK y hy
    exact (lt_psiW_iff N y b).2 ⟨ne_of_cmp_lt hyb,
      Or.inl ⟨hyb, (kLt_single _ _ _ _).2 fun t ht ↦ hK t (hsub t ht)⟩⟩

theorem s1_step (HT : TriLe N (n + 1)) (IH : Ik N (n + 1) k) : S1k N (n + 1) (k + 1) := by
  intro y c b hγ hβ hγm hβm hocc hlt hμ
  have hc := (OTW.psi_inv hγ).2.2.1
  have hb := (OTW.psi_inv hβ).2.2.1
  have hxo := hocc.size_le
  simp only [size_psiW] at hγm hβm hμ hxo
  obtain ⟨-, ⟨-, hK⟩ | ⟨-, hK⟩⟩ := (lt_psiW_iff N c b).1 hlt
  · rw [kLt_single] at hK
    rcases Kset_reach (fun t ↦ ltW (atomCmp N) t (psiW b)) hc hocc with
      ⟨z, hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
    · rwa [ltW_atoms N rfl rfl] at hB
    · rw [ltW_atoms N rfl rfl] at hB
      have h1 := hz.size_le
      simp only [size_psiW] at h1
      exact IH.s1 y z b (hc.of_occ hz) hβ (by simp; omega) (by simp; omega) hz' hB
        (by simp; omega)
    · have hyb := hK y hy
      exact (lt_psiW_iff N y b).2 ⟨ne_of_cmp_lt hyb,
        Or.inl ⟨hyb, (kLt_single _ _ _ _).2 fun t ht ↦ hK t (hsub t ht)⟩⟩
  · obtain ⟨t, ht, -⟩ := (kGe_single _ _ _ _).1 hK
    obtain ⟨hwo, hwB⟩ := occ_of_mem_Kset _ hb ht
    rw [ltW_atoms N rfl rfl] at hwB
    have hw : OTW N (psiW t) := hb.of_occ hwo
    have hx : OTW N (psiW y) := hc.of_occ hocc
    have h1 := hwo.size_le
    simp only [size_psiW] at h1
    rcases HT.eq_or_lt (AtomW.psiW hw) (AtomW.psiW hγ) (by simp; omega) (by simp; omega) hwB
      with heq | hlt'
    · have htc : t = c := by simpa using heq
      subst htc
      have hxt := IH.cb y t hγ (by simp; omega) hocc (by simp; omega)
      exact IH.s2 y t b hx hβ (by simp; omega) (by simp; omega) hwo hxt (by simp; omega)
    · have hxt := IH.s1 y c t hγ hw (by simp; omega) (by simp; omega) hocc hlt' (by simp; omega)
      exact IH.s2 y t b hx hβ (by simp; omega) (by simp; omega) hwo hxt (by simp; omega)

theorem s2_step (HL : LinLe N n) (HT : TriLe N (n + 1)) (IH : Ik N (n + 1) k) :
    S2k N (n + 1) (k + 1) := by
  intro c z b hγ hβ hγm hβm hocc hlt hμ
  have hc := (OTW.psi_inv hγ).2.2.1
  have hb := (OTW.psi_inv hβ).2.2.1
  have hw : OTW N (psiW z) := hb.of_occ hocc
  have h1 := hocc.size_le
  simp only [size_psiW] at h1 hγm hβm hμ
  have hasym : ltAtom N (psiW z) (psiW c) = false :=
    HT.asymm (AtomW.psiW hγ) (AtomW.psiW hw) (by simp; omega) (by simp; omega) hlt
  rcases hcmp : cmpA (atomCmp N) c b with _ | _ | _
  · -- c < b: K_β(c) is empty
    refine (lt_psiW_iff N c b).2 ⟨ne_of_cmp_lt hcmp,
      Or.inl ⟨hcmp, (kLt_single _ _ _ _).2 fun t ht ↦ ?_⟩⟩
    exfalso
    obtain ⟨hto, htB⟩ := occ_of_mem_Kset _ hc ht
    rw [ltW_atoms N rfl rfl] at htB
    have h2 := hto.size_le
    simp only [size_psiW] at h2
    have hx := IH.s1 t c z hγ hw (by simp; omega) (by simp; omega) hto hlt (by simp; omega)
    have hx' := IH.s2 t z b (hc.of_occ hto) hβ (by simp; omega) (by simp; omega) hocc hx
      (by simp; omega)
    rw [hx'] at htB
    cases htB
  · -- c = b: impossible
    exfalso
    have hcb := (HL.cmp_eq_iff hc hb (by omega) (by omega)).1 hcmp
    subst hcb
    have hK := (kLt_single _ _ _ _).1 (OTW.psi_inv hγ).2.2.2
    rcases Kset_reach (fun t ↦ ltW (atomCmp N) t (psiW c)) hc hocc with
      ⟨z', hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
    · rw [ltW_atoms N rfl rfl, hasym] at hB
      cases hB
    · rw [ltW_atoms N rfl rfl] at hB
      have hv : OTW N (psiW z') := hc.of_occ hz
      have h2 := hz.size_le
      simp only [size_psiW] at h2
      have hcv := IH.s2 c z z' hγ hv (by simp; omega) (by simp; omega) hz' hlt (by simp; omega)
      rw [HT.asymm (AtomW.psiW hv) (AtomW.psiW hγ) (by simp; omega) (by simp; omega) hB] at hcv
      cases hcv
    · have hzc := hK z hy
      have h3 : ltAtom N (psiW z) (psiW c) = true := (lt_psiW_iff N z c).2
        ⟨ne_of_cmp_lt hzc, Or.inl ⟨hzc, (kLt_single _ _ _ _).2 fun t ht ↦ hK t (hsub t ht)⟩⟩
      rw [hasym] at h3
      cases h3
  · -- b < c: b's ψ-term w = ψ_Ω(z) ≥ γ is reached
    have hbc : cmpA (atomCmp N) b c = .lt := by
      rw [HL.cmp_swap hc hb (by omega) (by omega), hcmp]
      rfl
    refine (lt_psiW_iff N c b).2 ⟨(ne_of_cmp_lt hbc).symm,
      Or.inr ⟨hbc, (kGe_single _ _ _ _).2 ?_⟩⟩
    rcases Kset_reach (fun t ↦ ltW (atomCmp N) t (psiW c)) hb hocc with
      ⟨z', hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
    · rw [ltW_atoms N rfl rfl, hasym] at hB
      cases hB
    · exfalso
      rw [ltW_atoms N rfl rfl] at hB
      have hv : OTW N (psiW z') := hb.of_occ hz
      have h2 := hz.size_le
      simp only [size_psiW] at h2
      have hcv := IH.s2 c z z' hγ hv (by simp; omega) (by simp; omega) hz' hlt (by simp; omega)
      rw [HT.asymm (AtomW.psiW hv) (AtomW.psiW hγ) (by simp; omega) (by simp; omega) hB] at hcv
      cases hcv
    · obtain ⟨-, ⟨hcz, -⟩ | ⟨-, hK⟩⟩ := (lt_psiW_iff N c z).1 hlt
      · exact ⟨z, hy, by rw [hcz]; simp⟩
      · obtain ⟨t, ht, hct⟩ := (kGe_single _ _ _ _).1 hK
        exact ⟨t, hsub t ht, hct⟩

theorem tr_step (HL : LinLe N n) (HT : TriLe N (n + 1)) (IH : Ik N (n + 1) k) :
    Trk N (n + 1) (k + 1) := by
  intro x y z hx hy hz hxm hym hzm h1 h2 hμ
  rcases hz.2.atom_cases hz.1 with rfl | ⟨a, rfl, ha, -⟩
  · rcases hx.2.atom_cases hx.1 with rfl | ⟨c, rfl, -, -⟩
    · rcases hy.2.atom_cases hy.1 with rfl | ⟨b, rfl, -, -⟩ <;> simp at h1
    · simp
  rcases hy.2.atom_cases hy.1 with rfl | ⟨b, rfl, hb, -⟩
  · simp at h2
  rcases hx.2.atom_cases hx.1 with rfl | ⟨c, rfl, hc, -⟩
  · simp at h1
  have hγ := hx.2
  have hβ := hy.2
  have hα := hz.2
  simp only [size_psiW] at hxm hym hzm hμ
  obtain ⟨-, hγ1 | ⟨-, hK⟩⟩ := (lt_psiW_iff N c b).1 h1
  · obtain ⟨-, hβ1 | ⟨-, hK⟩⟩ := (lt_psiW_iff N b a).1 h2
    · -- both by the first clause
      have hca := HL.cmp_trans hc hb ha (by omega) (by omega) (by omega) hγ1.1 hβ1.1
      refine (lt_psiW_iff N c a).2 ⟨ne_of_cmp_lt hca,
        Or.inl ⟨hca, (kLt_single _ _ _ _).2 fun t ht ↦ ?_⟩⟩
      have ht' : t ∈ Kset (fun y ↦ ltW (atomCmp N) y (psiW b)) c :=
        Kset_anti (fun y ↦ ltW (atomCmp N) y (psiW b)) (fun y ↦ ltW (atomCmp N) y (psiW a)) hc
          (fun v hv hB ↦ by
            rw [ltW_atoms N rfl rfl] at hB ⊢
            have := hv.size_le
            simp only [size_psiW] at this
            exact IH.tr _ _ _ (AtomW.psiW (hc.of_occ hv)) hy hz (by simp; omega)
              (by simp; omega) (by simp; omega) hB h2 (by simp; omega)) t ht
      have htb := (kLt_single _ _ _ _).1 hγ1.2 t ht'
      have hgood := good_of_mem_Kset hc ht'
      exact HL.cmp_trans hgood.1 hb ha (by omega) (by omega) (by omega) htb hβ1.1
    · -- β < α by the second clause: β ≤ w ⊑ a
      obtain ⟨t, ht, -⟩ := (kGe_single _ _ _ _).1 hK
      obtain ⟨hwo, hwB⟩ := occ_of_mem_Kset _ ha ht
      rw [ltW_atoms N rfl rfl] at hwB
      have hw := ha.of_occ hwo
      have h3 := hwo.size_le
      simp only [size_psiW] at h3
      have hγw : ltAtom N (psiW c) (psiW t) = true := by
        rcases HT.eq_or_lt (AtomW.psiW hw) hy (by simp; omega) (by simp; omega) hwB with heq | hlt
        · rw [heq]; exact h1
        · exact IH.tr _ _ _ hx hy (AtomW.psiW hw) (by simp; omega) (by simp; omega)
            (by simp; omega) h1 hlt (by simp; omega)
      exact IH.s2 c t a hγ hα (by simp; omega) (by simp; omega) hwo hγw (by simp; omega)
  · -- γ < β by the second clause: γ ≤ w ⊑ b
    obtain ⟨t, ht, -⟩ := (kGe_single _ _ _ _).1 hK
    obtain ⟨hwo, hwB⟩ := occ_of_mem_Kset _ hb ht
    rw [ltW_atoms N rfl rfl] at hwB
    have hw := hb.of_occ hwo
    have h3 := hwo.size_le
    simp only [size_psiW] at h3
    have hwα := IH.s1 t b a hβ hα (by simp; omega) (by simp; omega) hwo h2 (by simp; omega)
    rcases HT.eq_or_lt (AtomW.psiW hw) hx (by simp; omega) (by simp; omega) hwB with heq | hlt
    · rw [← heq]; exact hwα
    · exact IH.tr _ _ _ hx (AtomW.psiW hw) hz (by simp; omega) (by simp; omega) (by simp; omega)
        hlt hwα (by simp; omega)

theorem ik_all (HL : LinLe N n) : ∀ k, Ik N (n + 1) k
  | 0 => ⟨fun _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | k + 1 =>
    have IH := ik_all HL k
    ⟨cb_step IH, s1_step HL.triLe IH, s2_step HL HL.triLe IH, tr_step HL HL.triLe IH⟩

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

/-- Lemma 3.37 on the Ω-fragment: the order of atoms is linear on any finite set of atoms of
the fragment. -/
theorem isLinOn_OTW {S : Finset Term} (hS : ∀ A ∈ S, A.isAtom = true ∧ OTW N A) :
    IsLinOn (atomCmp N) S :=
  (linLe_all N (S.sup size)).isLinOn fun A hA ↦ ⟨hS A hA, Finset.le_sup (f := size) hA⟩

variable {N}

/-- Trichotomy and asymmetry on the atoms of the fragment. -/
theorem ltAtom_tri_OTW {x y : Term} (hx : AtomW N x) (hy : AtomW N y) (hne : x ≠ y) :
    ltAtom N y x = !ltAtom N x y :=
  (linLe_all N (max x.size y.size)).tri hx hy (le_max_left _ _) (le_max_right _ _) hne

/-- Transitivity on the atoms of the fragment. -/
theorem ltAtom_trans_OTW {x y z : Term} (hx : AtomW N x) (hy : AtomW N y) (hz : AtomW N z)
    (h1 : ltAtom N x y = true) (h2 : ltAtom N y z = true) : ltAtom N x z = true :=
  (linLe_all N (max x.size (max y.size z.size))).trans hx hy hz (by omega) (by omega)
    (by omega) h1 h2

/-- The comparison of terms of the fragment is antisymmetric. -/
theorem cmpOT_swap_OTW {x y : Term} (hx : OTW N x) (hy : OTW N y) :
    cmpOT N y x = (cmpOT N x y).swap :=
  (linLe_all N (max x.size y.size)).cmp_swap hx hy (le_max_left _ _) (le_max_right _ _)

/-- Two terms of the fragment are equal iff they compare equal. -/
theorem cmpOT_eq_iff_OTW {x y : Term} (hx : OTW N x) (hy : OTW N y) :
    cmpOT N x y = .eq ↔ x = y :=
  (linLe_all N (max x.size y.size)).cmp_eq_iff hx hy (le_max_left _ _) (le_max_right _ _)

/-- The comparison of terms of the fragment is transitive. -/
theorem cmpOT_trans_OTW {x y z : Term} (hx : OTW N x) (hy : OTW N y) (hz : OTW N z)
    (h1 : cmpOT N x y = .lt) (h2 : cmpOT N y z = .lt) : cmpOT N x z = .lt :=
  (linLe_all N (max x.size (max y.size z.size))).cmp_trans hx hy hz (by omega) (by omega)
    (by omega) h1 h2

end Main

end Term

end PiNColl
