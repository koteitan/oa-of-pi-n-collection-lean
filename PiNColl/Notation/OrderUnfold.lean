import PiNColl.Notation.Order
import PiNColl.Notation.Congr
import Mathlib.Tactic.Ring

/-!
# The recursion of `Term.ltAtom` is never cut off

`Term.ltAtom N β α` is defined by well-founded recursion on `Term.measure β α`: inside
`Term.ltCases`, a comparison of (x, y) is answered by `ltAtom N x y` when
`measure x y < measure β α`, and by `.eq` otherwise. This file shows that `ltCases` only looks
at pairs with a smaller measure (`ltCases_congr`). Hence `ltAtom` satisfies the recursion of
Definition 3.35 with the full order (`ltAtom_eq`):

  β < α ⟺ β ≠ α ∧ (α = I_N ∨ (β ≠ I_N ∧ ltCases N (atomCmp N) β α)).
-/

namespace PiNColl

namespace Term

/-! ### List helpers -/

section Lists

variable {X Y : Type*}

theorem all_congr' {l : List X} {p q : X → Bool} (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons, h x (by simp), ih (fun y hy ↦ h y (by simp [hy]))]

theorem any_congr' {l : List X} {p q : X → Bool} (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.any_cons, h x (by simp), ih (fun y hy ↦ h y (by simp [hy]))]

theorem find?_congr' {l : List X} {p q : X → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.find?_cons, h x (by simp), ih (fun y hy ↦ h y (by simp [hy]))]

theorem flatMap_congr' {l : List X} {f g : X → List Y} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, h x (by simp), ih (fun y hy ↦ h y (by simp [hy]))]

/-- A fold that keeps the accumulator or replaces it by the current element. -/
def KeepsOrTakes (F : Option X → X → Option X) : Prop :=
  ∀ acc x, F acc x = acc ∨ F acc x = some x

theorem foldl_mem {F : Option X → X → Option X} (hF : KeepsOrTakes F) :
    ∀ (l : List X) (acc : Option X) (d : X), l.foldl F acc = some d → acc = some d ∨ d ∈ l
  | [], _, _, h => Or.inl h
  | x :: l, acc, d, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_mem hF l _ d h with h1 | h1
    · rcases hF acc x with h2 | h2
      · exact Or.inl (h2 ▸ h1)
      · rw [h2] at h1
        cases h1
        exact Or.inr (by simp)
    · exact Or.inr (by simp [h1])

theorem foldl_congr_of {F G : Option X → X → Option X} {P : X → Prop} (hF : KeepsOrTakes F)
    (hFG : ∀ acc x, P x → (∀ d, acc = some d → P d) → F acc x = G acc x) :
    ∀ (l : List X) (acc : Option X), (∀ x ∈ l, P x) → (∀ d, acc = some d → P d) →
      l.foldl F acc = l.foldl G acc
  | [], _, _, _ => rfl
  | x :: l, acc, hl, hacc => by
    simp only [List.foldl_cons]
    rw [← hFG acc x (hl x (by simp)) hacc]
    refine foldl_congr_of hF hFG l _ (fun y hy ↦ hl y (by simp [hy])) ?_
    intro d hd
    rcases hF acc x with h1 | h1
    · rw [h1] at hd
      exact hacc d hd
    · rw [h1] at hd
      cases hd
      exact hl x (by simp)

end Lists

/-! ### Sizes -/

theorem size_le_of_mem_atoms {A : Term} : ∀ {x : Term}, A ∈ x.atoms → A.size ≤ x.size
  | x, h => by
    rcases kind_cases x with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | hA
    · simp [atoms] at h
    · simp only [atoms, List.mem_append] at h
      simp only [size]
      rcases h with h | h
      · have := size_le_of_mem_atoms h
        omega
      · have := size_le_of_mem_atoms h
        omega
    · simp only [atoms, List.mem_append] at h
      simp only [size]
      rcases h with h | h
      · have := size_le_of_mem_atoms h
        omega
      · have := size_le_of_mem_atoms h
        omega
    · rw [atoms_of_isAtom hA, List.mem_singleton] at h
      subst h
      exact le_rfl
termination_by x => x.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem size_lt_of_mem_fld : ∀ {f : FTerm} {y : Term}, y ∈ f.fld → y.size < f.size
  | .nil, _, h => by simp [FTerm.fld] at h
  | .cons c ξ f, y, h => by
    simp only [FTerm.fld, List.mem_cons] at h
    simp only [FTerm.size]
    rcases h with rfl | rfl | h
    · omega
    · omega
    · have := size_lt_of_mem_fld h
      omega

theorem size_lt_of_mem_toList : ∀ {f : FTerm} {p : Term × Term}, p ∈ f.toList →
    p.1.size < f.size ∧ p.2.size < f.size
  | .nil, _, h => by simp [FTerm.toList] at h
  | .cons c ξ f, p, h => by
    simp only [FTerm.toList, List.mem_cons] at h
    simp only [FTerm.size]
    rcases h with rfl | h
    · simp only
      omega
    · have := size_lt_of_mem_toList h
      omega

mutual

theorem size_lt_of_mem_Kset {below : Term → Bool} : ∀ {x y : Term}, y ∈ Kset below x →
    y.size < x.size
  | .zero, _, h => by simp [Kset] at h
  | .Omega, _, h => by simp [Kset] at h
  | .IN, _, h => by simp [Kset] at h
  | .add a b, y, h => by
    simp only [Kset, List.mem_append] at h
    simp only [size]
    rcases h with h | h
    · have := size_lt_of_mem_Kset h
      omega
    · have := size_lt_of_mem_Kset h
      omega
  | .phi a b, y, h => by
    simp only [Kset, List.mem_append] at h
    simp only [size]
    rcases h with h | h
    · have := size_lt_of_mem_Kset h
      omega
    · have := size_lt_of_mem_Kset h
      omega
  | .psi σ f a, y, h => by
    simp only [Kset] at h
    simp only [size]
    split_ifs at h
    · simp at h
    · simp only [List.mem_cons, List.mem_append, or_assoc] at h
      rcases h with rfl | h | h | h
      · omega
      · have := size_lt_of_mem_Kset h
        omega
      · have := size_lt_of_mem_Kset h
        omega
      · have := size_lt_of_mem_KsetF h
        omega
  | .dag _ a, y, h => by
    simp only [Kset] at h
    simp only [size]
    split_ifs at h
    · simp at h
    · have := size_lt_of_mem_Kset h
      omega
  | .ibr τ, y, h => by
    simp only [Kset] at h
    simp only [size]
    split_ifs at h
    · simp at h
    · have := size_lt_of_mem_Kset h
      omega
  | .coll a ρ S, y, h => by
    simp only [Kset] at h
    simp only [size]
    split_ifs at h
    · simp at h
    · have := size_lt_of_mem_Kset h
      omega

theorem size_lt_of_mem_KsetF {below : Term → Bool} : ∀ {f : FTerm} {y : Term},
    y ∈ KsetF below f → y.size < f.size
  | .nil, _, h => by simp [KsetF] at h
  | .cons c ξ f, y, h => by
    simp only [KsetF, List.mem_append, or_assoc] at h
    simp only [FTerm.size]
    rcases h with h | h | h
    · have := size_lt_of_mem_Kset h
      omega
    · have := size_lt_of_mem_Kset h
      omega
    · have := size_lt_of_mem_KsetF h
      omega

end

theorem size_lt_of_chainEnd_eq_dag {α S : Term} {k : ℕ} (h : chainEnd α = .dag k S) :
    S.size < α.size := by
  have := size_chainEnd_le α
  rw [h] at this
  simp only [size] at this
  omega

theorem size_chainEnd_lt {α : Term} (h : α.isPsi) : (chainEnd α).size < α.size := by
  cases α with
  | psi σ f a =>
    have := size_chainEnd_le σ
    simp only [chainEnd, size]
    omega
  | _ => simp [isPsi] at h

/-! ### The measure -/

theorem measure_comm (x y : Term) : measure x y = measure y x := by
  unfold measure
  rw [max_comm, Nat.add_comm x.size]

theorem measure_mono {a b x y : Term} (ha : a.size ≤ x.size) (hb : b.size ≤ y.size) :
    measure a b ≤ measure x y := by
  unfold measure
  have h1 : max a.size b.size ≤ max x.size y.size := max_le_max ha hb
  have h2 := Nat.pow_le_pow_left h1 2
  omega

theorem measure_lt_left {x y β α : Term} (h1 : x.size < β.size) (h2 : y.size ≤ α.size) :
    measure x y < measure β α := by
  unfold measure
  have h3 : max x.size y.size ≤ max β.size α.size := max_le_max h1.le h2
  have h4 := Nat.pow_le_pow_left h3 2
  omega

theorem measure_lt_right {x y β α : Term} (h1 : x.size ≤ β.size) (h2 : y.size < α.size) :
    measure x y < measure β α := by
  rw [measure_comm x, measure_comm β]
  exact measure_lt_left h2 h1

/-- Two terms both shorter than max(ℓβ, ℓα). -/
theorem measure_lt_small {x y β α : Term} (h1 : x.size < max β.size α.size)
    (h2 : y.size < max β.size α.size) : measure x y < measure β α := by
  unfold measure
  have h3 : max x.size y.size + 1 ≤ max β.size α.size := Nat.succ_le_of_lt (max_lt h1 h2)
  have h4 := Nat.pow_le_pow_left h3 2
  have h5 : (max x.size y.size + 1) ^ 2 = max x.size y.size ^ 2 + 2 * max x.size y.size + 1 := by
    ring
  have h6 : x.size ≤ max x.size y.size := le_max_left _ _
  have h7 : y.size ≤ max x.size y.size := le_max_right _ _
  omega

/-! ### Comparisons of pairs with a smaller measure -/

variable {ac ac' : Term → Term → Ordering}

/-- `ac` and `ac'` agree on the pairs with measure below `M`. -/
def Loc (ac ac' : Term → Term → Ordering) (M : ℕ) : Prop :=
  ∀ x y, measure x y < M → ac x y = ac' x y

theorem cmpA_congr_lt {M : ℕ} (H : Loc ac ac' M) {x y : Term} (h : measure x y < M) :
    cmpA ac x y = cmpA ac' x y :=
  cmpA_congr (S := {A | A.size ≤ x.size}) (T := {B | B.size ≤ y.size})
    (fun A hA B hB ↦ H A B (lt_of_le_of_lt (measure_mono hA hB) h))
    (fun _ hA ↦ size_le_of_mem_atoms hA) (fun _ hB ↦ size_le_of_mem_atoms hB)

theorem ltW_congr {M : ℕ} (H : Loc ac ac' M) {x y : Term} (h : measure x y < M) :
    ltW ac x y = ltW ac' x y := by
  simp only [ltW, cmpA_congr_lt H h]

theorem leW_congr {M : ℕ} (H : Loc ac ac' M) {x y : Term} (h : measure x y < M) :
    leW ac x y = leW ac' x y := by
  simp only [leW, cmpA_congr_lt H h]

/-- The atoms shorter than max(ℓβ, ℓα). -/
def Small (β α : Term) : Set Term := {A | A.size < max β.size α.size}

theorem agreeOn_small {β α : Term} (H : Loc ac ac' (measure β α)) :
    AgreeOn ac ac' (Small β α) :=
  fun A hA B hB ↦ H A B (measure_lt_small hA hB)

theorem atomsIn_small {β α x : Term} (h : x.size < max β.size α.size) :
    AtomsIn (Small β α) x :=
  fun _ hA ↦ lt_of_le_of_lt (size_le_of_mem_atoms hA) h

/-! ### K_X(α) -/

mutual

theorem Kset_congr {below below' : Term → Bool} {n : ℕ}
    (hb : ∀ y : Term, y.size ≤ n → below y = below' y) :
    ∀ {x : Term}, x.size ≤ n → Kset below x = Kset below' x
  | .zero, _ => by simp [Kset]
  | .Omega, _ => by simp [Kset]
  | .IN, _ => by simp [Kset]
  | .add a b, h => by
    simp only [Kset, Kset_congr hb (x := a) (by simp only [size] at h; omega),
      Kset_congr hb (x := b) (by simp only [size] at h; omega)]
  | .phi a b, h => by
    simp only [Kset, Kset_congr hb (x := a) (by simp only [size] at h; omega),
      Kset_congr hb (x := b) (by simp only [size] at h; omega)]
  | .psi σ f a, h => by
    simp only [Kset, hb _ h, Kset_congr hb (x := σ) (by simp only [size] at h; omega),
      Kset_congr hb (x := a) (by simp only [size] at h; omega),
      KsetF_congr hb (f := f) (by simp only [size] at h; omega)]
  | .dag i a, h => by
    simp only [Kset, hb _ h, Kset_congr hb (x := a) (by simp only [size] at h; omega)]
  | .ibr τ, h => by
    simp only [Kset, hb _ h, Kset_congr hb (x := τ) (by simp only [size] at h; omega)]
  | .coll a ρ S, h => by
    simp only [Kset, hb _ h, Kset_congr hb (x := ρ) (by simp only [size] at h; omega)]

theorem KsetF_congr {below below' : Term → Bool} {n : ℕ}
    (hb : ∀ y : Term, y.size ≤ n → below y = below' y) :
    ∀ {f : FTerm}, f.size ≤ n → KsetF below f = KsetF below' f
  | .nil, _ => by simp [KsetF]
  | .cons c ξ f, h => by
    simp only [KsetF, Kset_congr hb (x := c) (by simp only [FTerm.size] at h; omega),
      Kset_congr hb (x := ξ) (by simp only [FTerm.size] at h; omega),
      KsetF_congr hb (f := f) (by simp only [FTerm.size] at h; omega)]

end

theorem kLt_congr {M : ℕ} (H : Loc ac ac' M) {δ a : Term} {xs : List Term} {n : ℕ}
    (hxs : ∀ x ∈ xs, x.size ≤ n) (hδ : ∀ y : Term, y.size ≤ n → measure y δ < M)
    (ha : ∀ y : Term, y.size < n → measure y a < M) : kLt ac δ xs a = kLt ac' δ xs a := by
  unfold kLt
  rw [flatMap_congr' (fun x hx ↦ Kset_congr (fun y hy ↦ ltW_congr H (hδ y hy)) (hxs x hx))]
  refine all_congr' fun y hy ↦ ?_
  obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 hy
  exact ltW_congr H (ha y (lt_of_lt_of_le (size_lt_of_mem_Kset hyx) (hxs x hx)))

theorem kGe_congr {M : ℕ} (H : Loc ac ac' M) {δ b : Term} {xs : List Term} {n : ℕ}
    (hxs : ∀ x ∈ xs, x.size ≤ n) (hδ : ∀ y : Term, y.size ≤ n → measure y δ < M)
    (hb : ∀ y : Term, y.size < n → measure b y < M) : kGe ac δ xs b = kGe ac' δ xs b := by
  unfold kGe
  rw [flatMap_congr' (fun x hx ↦ Kset_congr (fun y hy ↦ ltW_congr H (hδ y hy)) (hxs x hx))]
  refine any_congr' fun y hy ↦ ?_
  obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 hy
  exact leW_congr H (hb y (lt_of_lt_of_le (size_lt_of_mem_Kset hyx) (hxs x hx)))

/-! ### f <^b_lx g -/

section Lx

variable {S : Set Term}

theorem subT_congr (h : AgreeOn ac ac' S) {e d : Term} (he : AtomsIn S e) (hd : AtomsIn S d) :
    subT ac e d = subT ac' e d ∧ AtomsIn S (subT ac e d) := by
  unfold subT
  split
  · exact ⟨rfl, atomsIn_zero⟩
  · exact ⟨rfl, he⟩
  · rename_i p r q s
    rw [atomsIn_add] at he hd
    rw [cmpA_congr_on h he.1 hd.1]
    have := subT_congr h he.2 hd.2
    split_ifs
    · exact this
    · exact ⟨rfl, atomsIn_add.2 he⟩
  · rename_i p r q _ _
    rw [atomsIn_add] at he
    rw [cmpA_congr_on h he.1 hd]
    split_ifs
    · exact ⟨rfl, he.2⟩
    · exact ⟨rfl, atomsIn_add.2 he⟩
  · rename_i p q _ _ _
    rw [cmpA_congr_on h he (atomsIn_add.1 hd).1]
    split_ifs
    · exact ⟨rfl, atomsIn_zero⟩
    · exact ⟨rfl, he⟩
  · rename_i p q _ _ _ _
    rw [cmpA_congr_on h he hd]
    split_ifs
    · exact ⟨rfl, atomsIn_zero⟩
    · exact ⟨rfl, he⟩
termination_by e.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem keepsOrTakes_diffKey (ac : Term → Term → Ordering) :
    KeepsOrTakes (fun (acc : Option Term) (c : Term) ↦
      match acc with
      | none => some c
      | some d => if cmpA ac c d == .lt then some c else some d) := by
  intro acc x
  cases acc with
  | none => exact Or.inr rfl
  | some d =>
    simp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem mem_of_diffKey {f g : List (Term × Term)} {b c : Term}
    (h : diffKey ac f g b = some c) : c ∈ f.map (·.1) ++ g.map (·.1) := by
  unfold diffKey at h
  rcases foldl_mem (keepsOrTakes_diffKey ac) _ none c h with h1 | h1
  · cases h1
  · exact (List.mem_filter.1 h1).1

theorem atomsIn_of_diffKey {f g : List (Term × Term)} (hf : PairsIn S f) (hg : PairsIn S g)
    {b c : Term} (h : diffKey ac f g b = some c) : AtomsIn S c := by
  have := mem_of_diffKey h
  simp only [List.mem_append, List.mem_map] at this
  rcases this with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (hf p hp).1
  · exact (hg p hp).1

theorem diffKey_congr (h : AgreeOn ac ac' S) {f g : List (Term × Term)} (hf : PairsIn S f)
    (hg : PairsIn S g) {b : Term} (hb : AtomsIn S b) : diffKey ac f g b = diffKey ac' f g b := by
  have hks : ∀ x ∈ f.map (·.1) ++ g.map (·.1), AtomsIn S x := by
    intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (hf p hp).1
    · exact (hg p hp).1
  unfold diffKey
  rw [List.filter_congr (fun x hx ↦ by
    rw [cmpA_congr_on h hb (hks x hx), lookupT_congr h (hks x hx) hf,
      lookupT_congr h (hks x hx) hg,
      cmpA_congr_on h (atomsIn_lookupT ac' x hf) (atomsIn_lookupT ac' x hg)])]
  refine foldl_congr_of (P := AtomsIn S) (keepsOrTakes_diffKey ac) ?_ _ _
    (fun x hx ↦ hks x (List.mem_filter.1 hx).1) (by simp)
  intro acc x hx hacc
  cases acc with
  | none => rfl
  | some d => simp only [cmpA_congr_on h hx (hacc d rfl)]

theorem lxF_congr (h : AgreeOn ac ac' S) {L : Term} (hL : AtomsIn S L)
    {f g : List (Term × Term)} (hf : PairsIn S f) (hg : PairsIn S g) :
    ∀ (n : ℕ) {b : Term}, AtomsIn S b → lxF ac L f g n b = lxF ac' L f g n b
  | 0, _, _ => rfl
  | n + 1, b, hb => by
    have hcf : ∀ c, AtomsIn S (lookupT ac' c f) := fun c ↦ atomsIn_lookupT ac' c hf
    have hcg : ∀ c, AtomsIn S (lookupT ac' c g) := fun c ↦ atomsIn_lookupT ac' c hg
    simp only [lxF]
    rw [diffKey_congr h hf hg hb]
    rcases hd : diffKey ac' f g b with _ | c
    · rfl
    · have hc : AtomsIn S c := atomsIn_of_diffKey hf hg hd
      simp only
      rw [lookupT_congr h hc hf, lookupT_congr h hc hg, cmpA_congr_on h (hcf c) (hcg c),
        segsT_congr hL h (hcg c), segsT_congr hL h (hcf c),
        find?_congr' (l := segsT ac' L (lookupT ac' c g))
          (q := fun μ ↦ cmpA ac' (lookupT ac' c f) μ == .lt) (fun μ hμ ↦ by
            rw [cmpA_congr_on h (hcf c) (atomsIn_segsT ac' (hcg c) μ hμ)]),
        find?_congr' (l := segsT ac' L (lookupT ac' c f))
          (q := fun ν ↦ cmpA ac' (lookupT ac' c g) ν == .lt) (fun μ hμ ↦ by
            rw [cmpA_congr_on h (hcg c) (atomsIn_segsT ac' (hcf c) μ hμ)])]
      split
      · split
        · rfl
        · rename_i μ hμ
          have hμS : AtomsIn S μ := atomsIn_segsT ac' (hcg c) μ (List.mem_of_find?_eq_some hμ)
          refine all_congr' fun p hp ↦ ?_
          have hs := subT_congr h (hf p hp).1 hc
          have hs' : AtomsIn S (subT ac' p.1 c) := hs.1 ▸ hs.2
          rw [cmpA_congr_on h hc (hf p hp).1, tlT_congr hL h hμS, hs.1,
            thetaTT_congr hL h hs' (hf p hp).2,
            cmpA_congr_on h (atomsIn_tlT hL ac' hμS) (atomsIn_thetaTT hL ac' hs' (hf p hp).2),
            lxF_congr h hL hf hg n (hf p hp).1]
      · split
        · rfl
        · rename_i ν hν
          have hνS : AtomsIn S ν := atomsIn_segsT ac' (hcf c) ν (List.mem_of_find?_eq_some hν)
          refine any_congr' fun p hp ↦ ?_
          have hs := subT_congr h (hg p hp).1 hc
          have hs' : AtomsIn S (subT ac' p.1 c) := hs.1 ▸ hs.2
          rw [cmpA_congr_on h hc (hg p hp).1, tlT_congr hL h hνS, hs.1,
            thetaTT_congr hL h hs' (hg p hp).2,
            cmpA_congr_on h (atomsIn_tlT hL ac' hνS) (atomsIn_thetaTT hL ac' hs' (hg p hp).2),
            lxF_congr h hL hf hg n (hg p hp).1]

theorem lxLt_congr (h : AgreeOn ac ac' S) {L : Term} (hL : AtomsIn S L)
    {f g : List (Term × Term)} (hf : PairsIn S f) (hg : PairsIn S g) :
    lxLt ac L f g = lxLt ac' L f g :=
  lxF_congr h hL hf hg _ atomsIn_zero

end Lx

/-! ### Collapsed terms -/

theorem occurs_self (x : Term) : occurs x x = true := by
  cases x <;> simp [occurs]

mutual

theorem occurs_trans {a b : Term} (hab : occurs a b = true) :
    ∀ {x : Term}, occurs b x = true → occurs a x = true
  | .zero, h => by
    have : b = .zero := by simpa [occurs] using h
    subst this
    exact hab
  | .Omega, h => by
    have : b = .Omega := by simpa [occurs] using h
    subst this
    exact hab
  | .IN, h => by
    have : b = .IN := by simpa [occurs] using h
    subst this
    exact hab
  | .add x1 x2, h => by
    simp only [occurs, Bool.or_eq_true, beq_iff_eq, or_assoc] at h ⊢
    rcases h with h | h | h
    · subst h
      simpa [occurs, or_assoc] using hab
    · exact Or.inr (Or.inl (occurs_trans hab h))
    · exact Or.inr (Or.inr (occurs_trans hab h))
  | .phi x1 x2, h => by
    simp only [occurs, Bool.or_eq_true, beq_iff_eq, or_assoc] at h ⊢
    rcases h with h | h | h
    · subst h
      simpa [occurs, or_assoc] using hab
    · exact Or.inr (Or.inl (occurs_trans hab h))
    · exact Or.inr (Or.inr (occurs_trans hab h))
  | .psi σ f x1, h => by
    simp only [occurs, Bool.or_eq_true, beq_iff_eq, or_assoc] at h ⊢
    rcases h with h | h | h | h
    · subst h
      simpa [occurs, or_assoc] using hab
    · exact Or.inr (Or.inl (occurs_trans hab h))
    · exact Or.inr (Or.inr (Or.inl (occursF_trans hab h)))
    · exact Or.inr (Or.inr (Or.inr (occurs_trans hab h)))
  | .dag j x1, h => by
    simp only [occurs, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with h | h
    · subst h
      simpa [occurs] using hab
    · exact Or.inr (occurs_trans hab h)
  | .ibr x1, h => by
    simp only [occurs, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with h | h
    · subst h
      simpa [occurs] using hab
    · exact Or.inr (occurs_trans hab h)
  | .coll x1 x2 x3, h => by
    simp only [occurs, Bool.or_eq_true, beq_iff_eq, or_assoc] at h ⊢
    rcases h with h | h | h | h
    · subst h
      simpa [occurs, or_assoc] using hab
    · exact Or.inr (Or.inl (occurs_trans hab h))
    · exact Or.inr (Or.inr (Or.inl (occurs_trans hab h)))
    · exact Or.inr (Or.inr (Or.inr (occurs_trans hab h)))

theorem occursF_trans {a b : Term} (hab : occurs a b = true) :
    ∀ {f : FTerm}, occursF b f = true → occursF a f = true
  | .nil, h => by simp [occursF] at h
  | .cons c ξ f, h => by
    simp only [occursF, Bool.or_eq_true, or_assoc] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (occurs_trans hab h)
    · exact Or.inr (Or.inl (occurs_trans hab h))
    · exact Or.inr (Or.inr (occursF_trans hab h))

end

theorem occurs_chainEnd (τ : Term) : occurs (chainEnd τ) τ = true := by
  cases τ with
  | psi σ f a =>
    have := occurs_chainEnd σ
    simp [chainEnd, occurs, this]
  | _ => simp only [chainEnd]; exact occurs_self _
termination_by τ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem occurs_of_marker : ∀ {x τ T : Term}, marker x = some (τ, T) →
    occurs τ x = true ∧ occurs T x = true
  | .ibr σ, τ, T, h => by
    simp only [marker, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    simp [occurs, occurs_self, occurs_chainEnd]
  | .coll a σ S, τ, T, h => by
    simp only [marker, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    simp [occurs, occurs_self]
  | .psi σ f a, τ, T, h => by
    simp only [marker] at h
    have := occurs_of_marker h
    simp [occurs, this.1, this.2]
  | .dag i σ, τ, T, h => by
    simp only [marker] at h
    have := occurs_of_marker h
    simp [occurs, this.1, this.2]
  | .zero, _, _, h => by simp [marker] at h
  | .Omega, _, _, h => by simp [marker] at h
  | .IN, _, _, h => by simp [marker] at h
  | .add _ _, _, _, h => by simp [marker] at h
  | .phi _ _, _, _, h => by simp [marker] at h

theorem outerMarker_spec {x ρ T : Term} (h : outerMarker x = some (ρ, T)) :
    (occurs ρ x = true ∧ occurs T x = true) ∧ (ρ.size < x.size ∧ T.size < x.size) := by
  rw [outerMarker] at h
  split at h
  · simp at h
  · rename_i τ T1 hm
    have hx := occurs_of_marker hm
    have hs := marker_size hm
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      exact ⟨hx, hs.2, hs.1⟩
    · rename_i m hm2
      rw [h] at hm2
      have := outerMarker_spec hm2
      exact ⟨⟨occurs_trans this.1.1 hx.2, occurs_trans this.1.2 hx.2⟩,
        by omega, by omega⟩
termination_by x.size
decreasing_by exact hs.1

mutual

theorem size_uncoll_le {ρ S : Term} (hS : S.size ≤ ρ.size) :
    ∀ x : Term, (uncoll ρ S x).size ≤ x.size
  | .zero => by simp [uncoll]
  | .Omega => by simp [uncoll]
  | .IN => by simp [uncoll]
  | .add a b => by
    have := size_uncoll_le hS a
    have := size_uncoll_le hS b
    simp only [uncoll]
    split_ifs <;> simp only [size] <;> omega
  | .phi a b => by
    have := size_uncoll_le hS a
    have := size_uncoll_le hS b
    simp only [uncoll]
    split_ifs <;> simp only [size] <;> omega
  | .psi σ f a => by
    have := size_uncoll_le hS σ
    have := size_uncollF_le hS f
    have := size_uncoll_le hS a
    simp only [uncoll]
    split_ifs with h1
    · have : Term.psi σ f a = ρ := by simpa using h1
      rw [this]
      exact hS
    · simp only [size]
      omega
    · exact le_rfl
  | .dag j a => by
    have := size_uncoll_le hS a
    simp only [uncoll]
    split_ifs <;> simp only [size] <;> omega
  | .ibr τ => by
    have := size_uncoll_le hS τ
    have := size_pos τ
    simp only [uncoll]
    split_ifs <;> simp only [size] <;> omega
  | .coll a τ T => by
    have := size_uncoll_le hS a
    have := size_uncoll_le hS τ
    have := size_uncoll_le hS T
    simp only [uncoll]
    split_ifs <;> simp only [size] <;> omega

theorem size_uncollF_le {ρ S : Term} (hS : S.size ≤ ρ.size) :
    ∀ f : FTerm, (uncollF ρ S f).size ≤ f.size
  | .nil => by simp [uncollF]
  | .cons c ξ f => by
    have := size_uncoll_le hS c
    have := size_uncoll_le hS ξ
    have := size_uncollF_le hS f
    simp only [uncollF, FTerm.size]
    omega

end

theorem beq_eq_false_of_isPsi {ρ x : Term} (hρ : ρ.isPsi) (hx : x.isPsi = false) :
    (x == ρ) = false := by
  cases ρ <;> cases x <;> simp_all [isPsi]

mutual

theorem size_uncoll_lt {ρ S : Term} (hρ : ρ.isPsi) (hS : S.size < ρ.size) :
    ∀ {x : Term}, occurs ρ x = true → (uncoll ρ S x).size < x.size
  | .zero, h => by cases ρ <;> simp_all [occurs, isPsi]
  | .Omega, h => by cases ρ <;> simp_all [occurs, isPsi]
  | .IN, h => by cases ρ <;> simp_all [occurs, isPsi]
  | .add a b, h => by
    have hne := beq_eq_false_of_isPsi (x := .add a b) hρ rfl
    have h2 : occurs ρ a = true ∨ occurs ρ b = true := by simpa [occurs, hne] using h
    have ha := size_uncoll_le hS.le a
    have hb := size_uncoll_le hS.le b
    simp only [uncoll, if_pos h, size]
    rcases h2 with h2 | h2
    · have := size_uncoll_lt hρ hS h2
      omega
    · have := size_uncoll_lt hρ hS h2
      omega
  | .phi a b, h => by
    have hne := beq_eq_false_of_isPsi (x := .phi a b) hρ rfl
    have h2 : occurs ρ a = true ∨ occurs ρ b = true := by simpa [occurs, hne] using h
    have ha := size_uncoll_le hS.le a
    have hb := size_uncoll_le hS.le b
    simp only [uncoll, if_pos h, size]
    rcases h2 with h2 | h2
    · have := size_uncoll_lt hρ hS h2
      omega
    · have := size_uncoll_lt hρ hS h2
      omega
  | .psi σ f a, h => by
    have hσ := size_uncoll_le hS.le σ
    have hf := size_uncollF_le hS.le f
    have ha := size_uncoll_le hS.le a
    simp only [uncoll]
    by_cases h1 : Term.psi σ f a = ρ
    · rw [if_pos (by simpa using h1), h1]
      exact hS
    · rw [if_neg (by simpa using h1), if_pos h]
      have h2 : occurs ρ σ = true ∨ occursF ρ f = true ∨ occurs ρ a = true := by
        simpa [occurs, h1, or_assoc] using h
      simp only [size]
      rcases h2 with h2 | h2 | h2
      · have := size_uncoll_lt hρ hS h2
        omega
      · have := size_uncollF_lt hρ hS h2
        omega
      · have := size_uncoll_lt hρ hS h2
        omega
  | .dag j a, h => by
    have hne := beq_eq_false_of_isPsi (x := .dag j a) hρ rfl
    have h2 : occurs ρ a = true := by simpa [occurs, hne] using h
    simp only [uncoll, if_pos h, size]
    have := size_uncoll_lt hρ hS h2
    omega
  | .ibr τ, h => by
    have hne := beq_eq_false_of_isPsi (x := .ibr τ) hρ rfl
    have h2 : occurs ρ τ = true := by simpa [occurs, hne] using h
    have := size_pos τ
    simp only [uncoll]
    split_ifs
    · simp only [size]
      omega
    · simp only [size]
      have := size_uncoll_lt hρ hS h2
      omega
  | .coll a τ T, h => by
    have hne := beq_eq_false_of_isPsi (x := .coll a τ T) hρ rfl
    have h2 : occurs ρ a = true ∨ occurs ρ τ = true ∨ occurs ρ T = true := by
      simpa [occurs, hne, or_assoc] using h
    have ha := size_uncoll_le hS.le a
    have hτ := size_uncoll_le hS.le τ
    have hT := size_uncoll_le hS.le T
    simp only [uncoll]
    split_ifs
    · simp only [size]
      omega
    · simp only [size]
      rcases h2 with h2 | h2 | h2
      · have := size_uncoll_lt hρ hS h2
        omega
      · have := size_uncoll_lt hρ hS h2
        omega
      · have := size_uncoll_lt hρ hS h2
        omega

theorem size_uncollF_lt {ρ S : Term} (hρ : ρ.isPsi) (hS : S.size < ρ.size) :
    ∀ {f : FTerm}, occursF ρ f = true → (uncollF ρ S f).size < f.size
  | .nil, h => by simp [occursF] at h
  | .cons c ξ f, h => by
    have hc := size_uncoll_le hS.le c
    have hξ := size_uncoll_le hS.le ξ
    have hf := size_uncollF_le hS.le f
    simp only [occursF, Bool.or_eq_true, or_assoc] at h
    simp only [uncollF, FTerm.size]
    rcases h with h | h | h
    · have := size_uncoll_lt hρ hS h
      omega
    · have := size_uncoll_lt hρ hS h
      omega
    · have := size_uncollF_lt hρ hS h
      omega

end

theorem isPsi_of_prec {ρ T : Term} (h : prec ρ T) : ρ.isPsi := by
  cases ρ <;> simp_all [prec, isPsi]

/-- A non-trivial decomposition x = x0[ρ/T] has ρ, T and x0 shorter than x. -/
theorem decomp_false {x T ρ x0 : Term} (h : decomp x = some (T, ρ, x0, false)) :
    ρ.size < x.size ∧ T.size < x.size ∧ x0.size < x.size := by
  unfold decomp at h
  split at h
  · rename_i ρ' T' hm
    split_ifs at h with hp
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    subst h1 h2 h3
    have hm' := outerMarker_spec hm
    exact ⟨hm'.2.1, hm'.2.2,
      size_uncoll_lt (isPsi_of_prec hp) (size_lt_of_prec hp) hm'.1.1⟩
  · split at h
    · split_ifs at h
      simp at h
    · simp at h

/-- The trivial decomposition ρ = T[ρ/T]. -/
theorem decomp_true {x T ρ x0 : Term} (h : decomp x = some (T, ρ, x0, true)) :
    ρ = x ∧ x0 = T ∧ T.size < x.size := by
  unfold decomp at h
  split at h
  · split_ifs at h
    simp at h
  · split at h
    · rename_i heq
      split_ifs at h with hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, -⟩ := h
      subst h2
      refine ⟨rfl, h3.symm.trans h1, ?_⟩
      rw [← h1, ← heq]
      exact size_chainEnd_lt hx
    · simp at h

theorem layerOf_size {x T : Term} (h : layerOf x = some T) : T.size < x.size := by
  unfold layerOf at h
  rcases hd : decomp x with _ | ⟨T', ρ, x0, b⟩
  · rw [hd] at h
    simp at h
  · rw [hd] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    cases b
    · exact (decomp_false hd).2.1
    · exact (decomp_true hd).2.2

/-! ### The cases of Definition 3.35 -/

section Cases

variable (N : ℕ)

theorem case2_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    case2 ac β α = case2 ac' β α := by
  unfold case2
  split
  · rw [ltW_congr H (measure_lt_left (by simp only [size]; omega) le_rfl),
      leW_congr H (measure_lt_right le_rfl (by simp only [size]; omega))]
  · rfl

theorem case3_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    case3 ac β α = case3 ac' β α := by
  unfold case3
  split
  · rw [ltW_congr H (measure_lt_left (by simp only [size]; omega) le_rfl)]
  · rw [leW_congr H (measure_lt_right le_rfl (by simp only [size]; omega))]
  · rfl

theorem case4a_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    case4a ac β α = case4a ac' β α := by
  unfold case4a
  split
  · rename_i heq
    rw [ltW_congr H (measure_lt_left (by simp only [size]; omega) le_rfl),
      leW_congr H (measure_lt_right le_rfl (size_lt_of_chainEnd_eq_dag heq))]
  · rfl

theorem case4b_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    case4b ac β α = case4b ac' β α := by
  unfold case4b
  split
  · rename_i heq
    rw [leW_congr H (measure_lt_right le_rfl (by simp only [size]; omega)),
      ltW_congr H (measure_lt_left (size_lt_of_chainEnd_eq_dag heq) le_rfl)]
  · rfl

theorem case5a_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    case5a ac β α = case5a ac' β α := by
  unfold case5a
  split
  · rw [leW_congr H (measure_lt_left (by simp only [size]; omega) le_rfl)]
  · rfl

theorem atomsIn_baseOf {π b α : Term} {f : FTerm} :
    AtomsIn (Small (.psi π f b) α) (baseOf (.psi π f b)) := by
  have hm := le_max_left (Term.psi π f b).size α.size
  unfold baseOf
  split
  · rename_i τ T hτ
    have := (marker_size (x := π) (by simpa [marker] using hτ)).2
    rw [atomsIn_of_isAtom (by simp [isAtom])]
    show (Term.ibr τ).size < _
    simp only [size] at hm ⊢
    omega
  · rw [atomsIn_of_isAtom (by simp [isAtom])]
    show Term.IN.size < _
    have := size_pos π
    simp only [size] at hm ⊢
    omega

theorem pairsIn_toList {β α : Term} {f : FTerm} (hf : f.size < max β.size α.size) :
    PairsIn (Small β α) f.toList :=
  fun _ hp ↦ ⟨atomsIn_small (lt_trans (size_lt_of_mem_toList hp).1 hf),
    atomsIn_small (lt_trans (size_lt_of_mem_toList hp).2 hf)⟩

theorem case5_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    case5 ac β α = case5 ac' β α := by
  unfold case5
  split
  · rename_i π f b κ g a
    have hπ : π.size < (Term.psi π f b).size := by simp only [size]; omega
    have hb : b.size < (Term.psi π f b).size := by simp only [size]; omega
    have hf : f.size < (Term.psi π f b).size := by simp only [size]; omega
    have hκ : κ.size < (Term.psi κ g a).size := by simp only [size]; omega
    have ha : a.size < (Term.psi κ g a).size := by simp only [size]; omega
    have hg : g.size < (Term.psi κ g a).size := by simp only [size]; omega
    have hfld : ∀ x ∈ f.fld, x.size ≤ (Term.psi π f b).size - 1 := fun x hx ↦ by
      have := size_lt_of_mem_fld hx
      omega
    have gfld : ∀ x ∈ g.fld, x.size ≤ (Term.psi κ g a).size - 1 := fun x hx ↦ by
      have := size_lt_of_mem_fld hx
      omega
    have hxsβ : ∀ x ∈ π :: b :: f.fld, x.size ≤ (Term.psi π f b).size - 1 := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · exact hfld x hx
    have hxsα : ∀ x ∈ κ :: a :: g.fld, x.size ≤ (Term.psi κ g a).size - 1 := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · exact gfld x hx
    have hκs : ∀ x ∈ [κ], x.size ≤ (Term.psi κ g a).size - 1 := by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      omega
    have hδα : ∀ y : Term, y.size ≤ (Term.psi π f b).size - 1 →
        measure y (.psi κ g a) < measure (.psi π f b) (.psi κ g a) :=
      fun y hy ↦ measure_lt_left (by omega) le_rfl
    have haα : ∀ y : Term, y.size < (Term.psi π f b).size - 1 →
        measure y a < measure (.psi π f b) (.psi κ g a) :=
      fun y hy ↦ measure_lt_left (by omega) ha.le
    have hδβ : ∀ y : Term, y.size ≤ (Term.psi κ g a).size - 1 →
        measure y (.psi π f b) < measure (.psi π f b) (.psi κ g a) := fun y hy ↦ by
      rw [measure_comm]
      exact measure_lt_right le_rfl (by omega)
    have hbβ : ∀ y : Term, y.size < (Term.psi κ g a).size - 1 →
        measure b y < measure (.psi π f b) (.psi κ g a) :=
      fun y hy ↦ measure_lt_left hb (by omega)
    rw [ltW_congr H (measure_lt_right le_rfl hκ), ltW_congr H (measure_lt_left hb ha.le),
      kLt_congr H hxsβ hδα haα,
      ltW_congr H (measure_lt_small (lt_max_of_lt_right ha) (lt_max_of_lt_left hb)),
      kGe_congr H hxsα hδβ hbβ,
      ltW_congr H (measure_lt_small (lt_max_of_lt_right hκ) (lt_max_of_lt_left hπ)),
      kGe_congr H hκs hδβ hbβ, kLt_congr H hfld hδα haα, kGe_congr H gfld hδβ hbβ,
      lxLt_congr (agreeOn_small H) atomsIn_baseOf (pairsIn_toList (lt_max_of_lt_left hf))
        (pairsIn_toList (lt_max_of_lt_right hg))]
  · rfl

theorem case6_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    case6 N ac β α = case6 N ac' β α := by
  unfold case6
  congr 1
  · congr 1
    split
    · rename_i heq
      rw [ltW_congr H (measure_lt_left (decomp_false heq).1 le_rfl)]
    · rfl
  · congr 1
    split
    · rename_i heq
      rw [leW_congr H (measure_lt_right le_rfl (decomp_false heq).1)]
    · rfl

theorem case7_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    case7 ac β α = case7 ac' β α := by
  unfold case7
  split
  · rename_i hT hS
    have h1 := layerOf_size hT
    have h2 := layerOf_size hS
    rw [ltW_congr H (measure_lt_left h1 le_rfl), ltW_congr H (measure_lt_right le_rfl h2),
      ltW_congr H (measure_lt_small (lt_max_of_lt_right h2) (lt_max_of_lt_left h1))]
  · rfl

theorem case8_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    case8 ac β α = case8 ac' β α := by
  unfold case8
  split
  · rename_i T ρ β0 tβ S τ α0 tα hβ hα
    cases tβ <;> cases tα
    · have h1 := decomp_false hβ
      have h2 := decomp_false hα
      rw [ltW_congr H (measure_lt_left h1.1 h2.1.le),
        ltW_congr H (measure_lt_left h1.2.2 h2.2.2.le)]
    · have h1 := decomp_false hβ
      obtain ⟨rfl, rfl, h2⟩ := decomp_true hα
      rw [ltW_congr H (measure_lt_left h1.1 le_rfl),
        ltW_congr H (measure_lt_left h1.2.2 h2.le)]
    · obtain ⟨rfl, rfl, h1⟩ := decomp_true hβ
      have h2 := decomp_false hα
      rw [ltW_congr H (measure_lt_right le_rfl h2.1),
        ltW_congr H (measure_lt_left h1 h2.2.2.le)]
    · simp
  · rfl

/-- `ltCases` looks only at pairs with a smaller measure. -/
theorem ltCases_congr {β α : Term} (H : Loc ac ac' (measure β α)) :
    ltCases N ac β α = ltCases N ac' β α := by
  unfold ltCases
  rw [case2_congr H, case3_congr H, case4a_congr H, case4b_congr H, case5a_congr H,
    case5_congr H, case6_congr N H, case7_congr H, case8_congr H]

end Cases

/-- `ltAtom` satisfies the recursion of Definition 3.35 with the full order: no comparison
is cut off. -/
theorem ltAtom_eq (N : ℕ) (β α : Term) :
    ltAtom N β α = (if β == α then false else if α == .IN then true else if β == .IN then false
      else ltCases N (atomCmp N) β α) := by
  have key : ltCases N (fun x y ↦
      if _h : measure x y < measure β α then
        (if x == y then .eq else if ltAtom N x y then .lt else .gt)
      else .eq) β α = ltCases N (atomCmp N) β α :=
    ltCases_congr N (fun x y hxy ↦ by simp only [dif_pos hxy, atomCmp, atomCmpOf])
  rw [ltAtom, key]

end Term

end PiNColl
