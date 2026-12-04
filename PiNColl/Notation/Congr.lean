import PiNColl.Notation.FinOps

/-!
# The computations on terms look only at the atoms of their arguments

The functions of `Notation.Ops`, `Notation.BaseOps` and `Notation.FinOps` take the comparison
`ac` of atoms as a parameter. If two comparisons `ac` and `ac'` agree on a set `S` of atoms and
the arguments have their atoms in `S`, then the two results are equal (`*_congr`), and the
result has its atoms in `S` again (`atomsIn_*`). `Notation.OrderUnfold` uses this to show that
the recursion of `Term.ltAtom` is never cut off.
-/

namespace PiNColl

namespace Term

/-- `ac` and `ac'` agree on the atoms of `S`. -/
def AgreeOn (ac ac' : Term → Term → Ordering) (S : Set Term) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ac A B = ac' A B

/-- The pairs of `l` have their atoms in `S`. -/
def PairsIn (S : Set Term) (l : List (Term × Term)) : Prop :=
  ∀ p ∈ l, AtomsIn S p.1 ∧ AtomsIn S p.2

section Congr

variable {ac ac' : Term → Term → Ordering} {S : Set Term}

@[simp] theorem pairsIn_nil : PairsIn S [] := by simp [PairsIn]

@[simp] theorem pairsIn_cons {p : Term × Term} {l : List (Term × Term)} :
    PairsIn S (p :: l) ↔ (AtomsIn S p.1 ∧ AtomsIn S p.2) ∧ PairsIn S l := by
  simp [PairsIn]

theorem atomsIn_one : AtomsIn S one := by simp [one]

/-- `cmpA ac x y` uses `ac` only on an atom of x and an atom of y. -/
theorem cmpA_congr {S T : Set Term} (h : ∀ A ∈ S, ∀ B ∈ T, ac A B = ac' A B) {x y : Term}
    (hx : AtomsIn S x) (hy : AtomsIn T y) : cmpA ac x y = cmpA ac' x y := by
  rcases kind_cases x with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hxA <;>
    rcases kind_cases y with rfl | ⟨b1, b2, rfl⟩ | ⟨b1, b2, rfl⟩ | hyA
  · simp
  · rw [cmpA_zero_left (by simp), cmpA_zero_left (by simp)]
  · rw [cmpA_zero_left (by simp), cmpA_zero_left (by simp)]
  · have hne := ne_zero_of_isPrincipal (isPrincipal_of_isAtom hyA)
    rw [cmpA_zero_left hne, cmpA_zero_left hne]
  · rw [cmpA_zero_right (by simp), cmpA_zero_right (by simp)]
  · rw [atomsIn_add] at hx hy
    rw [cmpA_add_add, cmpA_add_add, cmpA_congr h hx.1 hy.1, cmpA_congr h hx.2 hy.2]
  · have hp : (Term.phi b1 b2).isPrincipal := by simp [isPrincipal]
    rw [cmpA_add_prin _ _ hp, cmpA_add_prin _ _ hp, cmpA_congr h (atomsIn_add.1 hx).1 hy]
  · have hp := isPrincipal_of_isAtom hyA
    rw [cmpA_add_prin _ _ hp, cmpA_add_prin _ _ hp, cmpA_congr h (atomsIn_add.1 hx).1 hy]
  · rw [cmpA_zero_right (by simp), cmpA_zero_right (by simp)]
  · have hp : (Term.phi a1 a2).isPrincipal := by simp [isPrincipal]
    rw [cmpA_prin_add hp, cmpA_prin_add hp, cmpA_congr h hx (atomsIn_add.1 hy).1]
  · rw [cmpA_phi_phi, cmpA_phi_phi, cmpA_congr h (atomsIn_phi.1 hx).1 (atomsIn_phi.1 hy).1,
      cmpA_congr h (atomsIn_phi.1 hx).2 hy, cmpA_congr h (atomsIn_phi.1 hx).2 (atomsIn_phi.1 hy).2,
      cmpA_congr h hx (atomsIn_phi.1 hy).2]
  · rw [cmpA_phi_atom _ _ hyA, cmpA_phi_atom _ _ hyA, cmpA_congr h (atomsIn_phi.1 hx).1 hy,
      cmpA_congr h (atomsIn_phi.1 hx).2 hy]
  · have hne := ne_zero_of_isPrincipal (isPrincipal_of_isAtom hxA)
    rw [cmpA_zero_right hne, cmpA_zero_right hne]
  · have hp := isPrincipal_of_isAtom hxA
    rw [cmpA_prin_add hp, cmpA_prin_add hp, cmpA_congr h hx (atomsIn_add.1 hy).1]
  · rw [cmpA_atom_phi hxA, cmpA_atom_phi hxA, cmpA_congr h hx (atomsIn_phi.1 hy).1,
      cmpA_congr h hx (atomsIn_phi.1 hy).2]
  · rw [cmpA_atom_atom hxA hyA, cmpA_atom_atom hxA hyA]
    exact h x ((atomsIn_of_isAtom hxA).1 hx) y ((atomsIn_of_isAtom hyA).1 hy)
termination_by x.size + y.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem cmpA_congr_on (h : AgreeOn ac ac' S) {x y : Term} (hx : AtomsIn S x)
    (hy : AtomsIn S y) : cmpA ac x y = cmpA ac' x y :=
  cmpA_congr h hx hy

/-! ### Ops -/

theorem atomsIn_addPrin (ac : Term → Term → Ordering) {a r : Term} (ha : AtomsIn S a)
    (hr : AtomsIn S r) : AtomsIn S (addPrin ac a r) := by
  by_cases h0 : r = .zero
  · subst h0
    simpa [addPrin] using ha
  · rw [addPrin_of_ne_zero h0]
    split_ifs
    · exact hr
    · exact atomsIn_add.2 ⟨ha, hr⟩

theorem addPrin_congr (h : AgreeOn ac ac' S) {a r : Term} (ha : AtomsIn S a)
    (hr : AtomsIn S r) : addPrin ac a r = addPrin ac' a r := by
  by_cases h0 : r = .zero
  · subst h0
    simp [addPrin]
  · rw [addPrin_of_ne_zero h0, addPrin_of_ne_zero h0, cmpA_congr_on h ha (atomsIn_head hr)]

theorem atomsIn_addT (ac : Term → Term → Ordering) {α β : Term} (hα : AtomsIn S α)
    (hβ : AtomsIn S β) : AtomsIn S (addT ac α β) := by
  rcases kind_cases α with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hA
  · simpa [addT] using hβ
  · rw [atomsIn_add] at hα
    simp only [addT]
    exact atomsIn_addPrin ac hα.1 (atomsIn_addT ac hα.2 hβ)
  · rw [addT_of_isPrincipal (by simp [isPrincipal])]
    exact atomsIn_addPrin ac hα hβ
  · rw [addT_of_isPrincipal (isPrincipal_of_isAtom hA)]
    exact atomsIn_addPrin ac hα hβ
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem addT_congr (h : AgreeOn ac ac' S) {α β : Term} (hα : AtomsIn S α) (hβ : AtomsIn S β) :
    addT ac α β = addT ac' α β := by
  rcases kind_cases α with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hA
  · simp [addT]
  · rw [atomsIn_add] at hα
    simp only [addT]
    rw [addT_congr h hα.2 hβ]
    exact addPrin_congr h hα.1 (atomsIn_addT ac' hα.2 hβ)
  · rw [addT_of_isPrincipal (by simp [isPrincipal]), addT_of_isPrincipal (by simp [isPrincipal])]
    exact addPrin_congr h hα hβ
  · rw [addT_of_isPrincipal (isPrincipal_of_isAtom hA),
      addT_of_isPrincipal (isPrincipal_of_isAtom hA)]
    exact addPrin_congr h hα hβ
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem fixedBy_congr (h : AgreeOn ac ac' S) {x y : Term} (hx : AtomsIn S x) (hy : AtomsIn S y) :
    fixedBy ac x y = fixedBy ac' x y := by
  cases y with
  | phi δ ε => simp only [fixedBy, cmpA_congr_on h hx (atomsIn_phi.1 hy).1]
  | _ => simp only [fixedBy, cmpA_congr_on h hx hy]

theorem atomsIn_phiNT (ac : Term → Term → Ordering) {x y : Term} (hx : AtomsIn S x)
    (hy : AtomsIn S y) : AtomsIn S (phiNT ac x y) := by
  unfold phiNT
  split_ifs
  · exact hx
  · exact hy
  · exact atomsIn_phi.2 ⟨hx, hy⟩

theorem phiNT_congr (h : AgreeOn ac ac' S) {x y : Term} (hx : AtomsIn S x) (hy : AtomsIn S y) :
    phiNT ac x y = phiNT ac' x y := by
  simp only [phiNT, fixedBy_congr h hx hy]

theorem atomsIn_opowT (ac : Term → Term → Ordering) {α : Term} (hα : AtomsIn S α) :
    AtomsIn S (opowT ac α) := by
  unfold opowT
  exact atomsIn_phiNT ac atomsIn_zero hα

theorem opowT_congr (h : AgreeOn ac ac' S) {α : Term} (hα : AtomsIn S α) :
    opowT ac α = opowT ac' α := by
  unfold opowT
  exact phiNT_congr h atomsIn_zero hα

variable {L : Term} (hL : AtomsIn S L)
include hL

theorem atomsIn_mulAtom (ac : Term → Term → Ordering) {ξ : Term} (hξ : AtomsIn S ξ) :
    AtomsIn S (mulAtom ac L ξ) := by
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [mulAtom]
  · rw [atomsIn_add] at hξ
    simp only [mulAtom]
    exact atomsIn_addT ac (atomsIn_mulAtom ac hξ.1) (atomsIn_mulAtom ac hξ.2)
  · rw [mulAtom_of_isPrincipal (by simp [isPrincipal])]
    exact atomsIn_opowT ac (atomsIn_addT ac hL (atomsIn_logT hξ))
  · rw [mulAtom_of_isPrincipal (isPrincipal_of_isAtom hA)]
    exact atomsIn_opowT ac (atomsIn_addT ac hL (atomsIn_logT hξ))
termination_by ξ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem mulAtom_congr (h : AgreeOn ac ac' S) {ξ : Term} (hξ : AtomsIn S ξ) :
    mulAtom ac L ξ = mulAtom ac' L ξ := by
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [mulAtom]
  · rw [atomsIn_add] at hξ
    simp only [mulAtom]
    rw [mulAtom_congr h hξ.1, mulAtom_congr h hξ.2]
    exact addT_congr h (atomsIn_mulAtom hL ac' hξ.1) (atomsIn_mulAtom hL ac' hξ.2)
  · rw [mulAtom_of_isPrincipal (by simp [isPrincipal]),
      mulAtom_of_isPrincipal (by simp [isPrincipal]), addT_congr h hL (atomsIn_logT hξ)]
    exact opowT_congr h (atomsIn_addT ac' hL (atomsIn_logT hξ))
  · rw [mulAtom_of_isPrincipal (isPrincipal_of_isAtom hA),
      mulAtom_of_isPrincipal (isPrincipal_of_isAtom hA), addT_congr h hL (atomsIn_logT hξ)]
    exact opowT_congr h (atomsIn_addT ac' hL (atomsIn_logT hξ))
termination_by ξ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem atomsIn_powAtom (ac : Term → Term → Ordering) {ξ : Term} (hξ : AtomsIn S ξ) :
    AtomsIn S (powAtom ac L ξ) :=
  atomsIn_opowT ac (atomsIn_mulAtom hL ac hξ)

theorem powAtom_congr (h : AgreeOn ac ac' S) {ξ : Term} (hξ : AtomsIn S ξ) :
    powAtom ac L ξ = powAtom ac' L ξ := by
  unfold powAtom
  rw [mulAtom_congr hL h hξ]
  exact opowT_congr h (atomsIn_mulAtom hL ac' hξ)

theorem atomsIn_thetaTT (ac : Term → Term → Ordering) {b ξ : Term} (hb : AtomsIn S b)
    (hξ : AtomsIn S ξ) : AtomsIn S (thetaTT ac L b ξ) := by
  rcases kind_cases b with rfl | ⟨p, r, rfl⟩ | ⟨a, a', rfl⟩ | hA
  · simpa [thetaTT] using hξ
  · rw [atomsIn_add] at hb
    simp only [thetaTT]
    exact atomsIn_phiNT ac (atomsIn_logT hb.1)
      (atomsIn_mulAtom hL ac (atomsIn_thetaTT ac hb.2 hξ))
  · rw [thetaTT_of_isPrincipal (by simp [isPrincipal])]
    exact atomsIn_phiNT ac (atomsIn_logT hb) (atomsIn_mulAtom hL ac hξ)
  · rw [thetaTT_of_isPrincipal (isPrincipal_of_isAtom hA)]
    exact atomsIn_phiNT ac (atomsIn_logT hb) (atomsIn_mulAtom hL ac hξ)
termination_by b.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem thetaTT_congr (h : AgreeOn ac ac' S) {b ξ : Term} (hb : AtomsIn S b) (hξ : AtomsIn S ξ) :
    thetaTT ac L b ξ = thetaTT ac' L b ξ := by
  rcases kind_cases b with rfl | ⟨p, r, rfl⟩ | ⟨a, a', rfl⟩ | hA
  · simp [thetaTT]
  · rw [atomsIn_add] at hb
    simp only [thetaTT]
    rw [thetaTT_congr h hb.2 hξ, mulAtom_congr hL h (atomsIn_thetaTT hL ac' hb.2 hξ)]
    exact phiNT_congr h (atomsIn_logT hb.1)
      (atomsIn_mulAtom hL ac' (atomsIn_thetaTT hL ac' hb.2 hξ))
  · rw [thetaTT_of_isPrincipal (by simp [isPrincipal]),
      thetaTT_of_isPrincipal (by simp [isPrincipal]), mulAtom_congr hL h hξ]
    exact phiNT_congr h (atomsIn_logT hb) (atomsIn_mulAtom hL ac' hξ)
  · rw [thetaTT_of_isPrincipal (isPrincipal_of_isAtom hA),
      thetaTT_of_isPrincipal (isPrincipal_of_isAtom hA), mulAtom_congr hL h hξ]
    exact phiNT_congr h (atomsIn_logT hb) (atomsIn_mulAtom hL ac' hξ)
termination_by b.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-! ### BaseOps -/

omit hL in
theorem atomsIn_subLeftAtom (ac : Term → Term → Ordering) {x : Term} (hx : AtomsIn S x) :
    AtomsIn S (subLeftAtom ac L x) := by
  rcases kind_cases x with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [subLeftAtom]
  · rw [atomsIn_add] at hx
    simp only [subLeftAtom]
    split_ifs
    · exact hx.2
    · exact atomsIn_add.2 hx
  · rw [subLeftAtom_of_isPrincipal (by simp [isPrincipal])]
    split_ifs
    · exact atomsIn_zero
    · exact hx
  · rw [subLeftAtom_of_isPrincipal (isPrincipal_of_isAtom hA)]
    split_ifs
    · exact atomsIn_zero
    · exact hx

theorem subLeftAtom_congr (h : AgreeOn ac ac' S) {x : Term} (hx : AtomsIn S x) :
    subLeftAtom ac L x = subLeftAtom ac' L x := by
  rcases kind_cases x with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [subLeftAtom]
  · simp only [subLeftAtom, cmpA_congr_on h (atomsIn_add.1 hx).1 hL]
  · rw [subLeftAtom_of_isPrincipal (by simp [isPrincipal]),
      subLeftAtom_of_isPrincipal (by simp [isPrincipal]), cmpA_congr_on h hx hL]
  · rw [subLeftAtom_of_isPrincipal (isPrincipal_of_isAtom hA),
      subLeftAtom_of_isPrincipal (isPrincipal_of_isAtom hA), cmpA_congr_on h hx hL]

omit hL in
theorem atomsIn_divPrin (ac : Term → Term → Ordering) {p : Term} (hp : AtomsIn S p) :
    AtomsIn S (divPrin ac L p) :=
  atomsIn_opowT ac (atomsIn_subLeftAtom ac (atomsIn_logT hp))

theorem divPrin_congr (h : AgreeOn ac ac' S) {p : Term} (hp : AtomsIn S p) :
    divPrin ac L p = divPrin ac' L p := by
  unfold divPrin
  rw [subLeftAtom_congr hL h (atomsIn_logT hp)]
  exact opowT_congr h (atomsIn_subLeftAtom ac' (atomsIn_logT hp))

omit hL in
theorem atomsIn_divAtom (ac : Term → Term → Ordering) {e : Term} (he : AtomsIn S e) :
    AtomsIn S (divAtom ac L e) := by
  rcases kind_cases e with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [divAtom]
  · rw [atomsIn_add] at he
    simp only [divAtom]
    split_ifs
    · exact atomsIn_zero
    · exact atomsIn_addT ac (atomsIn_divPrin ac he.1) (atomsIn_divAtom ac he.2)
  · rw [divAtom_of_isPrincipal (by simp [isPrincipal])]
    split_ifs
    · exact atomsIn_zero
    · exact atomsIn_divPrin ac he
  · rw [divAtom_of_isPrincipal (isPrincipal_of_isAtom hA)]
    split_ifs
    · exact atomsIn_zero
    · exact atomsIn_divPrin ac he
termination_by e.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem divAtom_congr (h : AgreeOn ac ac' S) {e : Term} (he : AtomsIn S e) :
    divAtom ac L e = divAtom ac' L e := by
  rcases kind_cases e with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [divAtom]
  · rw [atomsIn_add] at he
    simp only [divAtom]
    rw [cmpA_congr_on h (atomsIn_logT he.1) hL, divPrin_congr hL h he.1, divAtom_congr h he.2,
      addT_congr h (atomsIn_divPrin ac' he.1) (atomsIn_divAtom ac' he.2)]
  · rw [divAtom_of_isPrincipal (by simp [isPrincipal]),
      divAtom_of_isPrincipal (by simp [isPrincipal]), cmpA_congr_on h (atomsIn_logT he) hL,
      divPrin_congr hL h he]
  · rw [divAtom_of_isPrincipal (isPrincipal_of_isAtom hA),
      divAtom_of_isPrincipal (isPrincipal_of_isAtom hA), cmpA_congr_on h (atomsIn_logT he) hL,
      divPrin_congr hL h he]
termination_by e.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

omit hL in
theorem atomsIn_logAtom (ac : Term → Term → Ordering) {ξ : Term} (hξ : AtomsIn S ξ) :
    AtomsIn S (logAtom ac L ξ) :=
  atomsIn_divAtom ac (atomsIn_logW hξ)

theorem logAtom_congr (h : AgreeOn ac ac' S) {ξ : Term} (hξ : AtomsIn S ξ) :
    logAtom ac L ξ = logAtom ac' L ξ :=
  divAtom_congr hL h (atomsIn_logW hξ)

theorem atomsIn_hdT (ac : Term → Term → Ordering) {ξ : Term} (hξ : AtomsIn S ξ) :
    AtomsIn S (hdT ac L ξ) :=
  atomsIn_powAtom hL ac (atomsIn_logAtom ac hξ)

theorem hdT_congr (h : AgreeOn ac ac' S) {ξ : Term} (hξ : AtomsIn S ξ) :
    hdT ac L ξ = hdT ac' L ξ := by
  unfold hdT
  rw [logAtom_congr hL h hξ]
  exact powAtom_congr hL h (atomsIn_logAtom ac' hξ)

theorem atomsIn_tlT (ac : Term → Term → Ordering) {ξ : Term} (hξ : AtomsIn S ξ) :
    AtomsIn S (tlT ac L ξ) := by
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simpa [tlT] using atomsIn_one
  · simp only [tlT]
    exact atomsIn_tlT ac (atomsIn_add.1 hξ).2
  · rw [tlT_of_isPrincipal (by simp [isPrincipal])]
    exact atomsIn_hdT hL ac hξ
  · rw [tlT_of_isPrincipal (isPrincipal_of_isAtom hA)]
    exact atomsIn_hdT hL ac hξ
termination_by ξ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem tlT_congr (h : AgreeOn ac ac' S) {ξ : Term} (hξ : AtomsIn S ξ) :
    tlT ac L ξ = tlT ac' L ξ := by
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [tlT]
  · simp only [tlT]
    exact tlT_congr h (atomsIn_add.1 hξ).2
  · rw [tlT_of_isPrincipal (by simp [isPrincipal]), tlT_of_isPrincipal (by simp [isPrincipal])]
    exact hdT_congr hL h hξ
  · rw [tlT_of_isPrincipal (isPrincipal_of_isAtom hA),
      tlT_of_isPrincipal (isPrincipal_of_isAtom hA)]
    exact hdT_congr hL h hξ
termination_by ξ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

omit hL in
theorem atomsIn_segsT (ac : Term → Term → Ordering) {ξ : Term} (hξ : AtomsIn S ξ) :
    ∀ μ ∈ segsT ac L ξ, AtomsIn S μ := by
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [segsT]
  · rw [atomsIn_add] at hξ
    intro μ hμ
    rcases mem_segsT_add.1 hμ with rfl | ⟨rfl, _⟩ | ⟨μ', hμ', _, rfl⟩
    · exact atomsIn_zero
    · exact hξ.1
    · exact atomsIn_add.2 ⟨hξ.1, atomsIn_segsT ac hξ.2 μ' hμ'⟩
  · rw [segsT_of_isPrincipal (by simp [isPrincipal])]
    simpa using hξ
  · rw [segsT_of_isPrincipal (isPrincipal_of_isAtom hA)]
    simpa using hξ
termination_by ξ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem segsT_congr (h : AgreeOn ac ac' S) {ξ : Term} (hξ : AtomsIn S ξ) :
    segsT ac L ξ = segsT ac' L ξ := by
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [segsT]
  · rw [atomsIn_add] at hξ
    simp only [segsT]
    rw [tlT_congr hL h hξ.1, cmpA_congr_on h hξ.2 (atomsIn_tlT hL ac' hξ.1), segsT_congr h hξ.2]
  · rw [segsT_of_isPrincipal (by simp [isPrincipal]), segsT_of_isPrincipal (by simp [isPrincipal])]
  · rw [segsT_of_isPrincipal (isPrincipal_of_isAtom hA),
      segsT_of_isPrincipal (isPrincipal_of_isAtom hA)]
termination_by ξ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

omit hL

/-! ### FinOps -/

theorem atomsIn_lookupT (ac : Term → Term → Ordering) (x : Term) {l : List (Term × Term)}
    (hl : PairsIn S l) : AtomsIn S (lookupT ac x l) := by
  induction l with
  | nil => simp [lookupT]
  | cons p rest ih =>
    rw [pairsIn_cons] at hl
    simp only [lookupT]
    split_ifs
    · exact hl.1.2
    · exact ih hl.2

theorem lookupT_congr (h : AgreeOn ac ac' S) {x : Term} (hx : AtomsIn S x)
    {l : List (Term × Term)} (hl : PairsIn S l) : lookupT ac x l = lookupT ac' x l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rw [pairsIn_cons] at hl
    simp only [lookupT, cmpA_congr_on h hl.1.1 hx, ih hl.2]

end Congr

end Term

end PiNColl
