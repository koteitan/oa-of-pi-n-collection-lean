import PiNColl.Notation.ArithOrder

/-!
# Arithmetic on terms in normal form

Computable operations on terms in normal form. Every comparison they make is `cmpA ac`, so
they depend on the atoms only through the atom comparison `ac`.

* `Term.addT ac α β`: α + β.
* `Term.phiNT ac x y`: φ_x(y). It returns x when y = 0 and x is an atom, and y when
  y is a fixed point of φ_x.
* `Term.opowT ac α`: ω^α.
* `Term.logT p`: the e with p = ω^e, for p additive principal.
* `Term.mulAtom ac L ξ`: Λ·ξ for an atom L with value Λ.
* `Term.powAtom ac L ξ`: Λ^ξ.
* `Term.thetaTT ac L b ξ`: θ̃_b(ξ; Λ) of Definition 3.1.

`Term.Agree ac ι S` says that `ac` compares the atoms of `S` as `ι` does, and
`Term.AtomsIn S α` that every atom of α is in `S`. Under these hypotheses each `*_spec`
theorem gives the value of the result, shows that it is in normal form, and shows that its
atoms are in `S`.
-/

namespace PiNColl

open Ordinal

universe u

namespace Term

/-! ### Definitions -/

/-- The term 1 = φ00 = ω^0. -/
def one : Term := .phi .zero .zero

/-- a + r for a additive principal: a is absorbed when it is below the first summand of r. -/
def addPrin (ac : Term → Term → Ordering) (a r : Term) : Term :=
  match r with
  | .zero => a
  | r => if cmpA ac a r.head = .lt then r else .add a r

/-- α + β in normal form. -/
def addT (ac : Term → Term → Ordering) : Term → Term → Term
  | .zero, β => β
  | .add a1 a2, β => addPrin ac a1 (addT ac a2 β)
  | α, β => addPrin ac α β

/-- φ_x(y) = y, decided by `cmpA ac`: y = φδε with x < δ, or y an atom above x. -/
def fixedBy (ac : Term → Term → Ordering) (x : Term) : Term → Bool
  | .phi δ _ => cmpA ac x δ == .lt
  | y => y.isAtom && cmpA ac x y == .lt

/-- φ_x(y) in normal form. -/
def phiNT (ac : Term → Term → Ordering) (x y : Term) : Term :=
  if y = .zero ∧ x.isAtom then x else if fixedBy ac x y then y else .phi x y

/-- ω^α in normal form. -/
def opowT (ac : Term → Term → Ordering) (α : Term) : Term := phiNT ac .zero α

/-- The exponent e with p = ω^e, for p additive principal: φ0γ = ω^γ, and every other
principal term is a fixed point of ω^·. -/
def logT : Term → Term
  | .phi .zero γ => γ
  | p => p

/-- Λ·ξ for an atom L with value Λ: Λ·ω^e = ω^{Λ+e}. -/
def mulAtom (ac : Term → Term → Ordering) (L : Term) : Term → Term
  | .zero => .zero
  | .add p rest => addT ac (mulAtom ac L p) (mulAtom ac L rest)
  | p => opowT ac (addT ac L (logT p))

/-- Λ^ξ = ω^{Λ·ξ} for an atom L with value Λ. -/
def powAtom (ac : Term → Term → Ordering) (L ξ : Term) : Term := opowT ac (mulAtom ac L ξ)

/-- θ̃_b(ξ; Λ) of Definition 3.1, computed summand by summand:
θ̃_{ω^e + b'}(ξ) = φ_e(Λ · θ̃_{b'}(ξ)). -/
def thetaTT (ac : Term → Term → Ordering) (L : Term) : Term → Term → Term
  | .zero, ξ => ξ
  | .add p rest, ξ => phiNT ac (logT p) (mulAtom ac L (thetaTT ac L rest ξ))
  | p, ξ => phiNT ac (logT p) (mulAtom ac L ξ)

/-! ### Equations -/

section Equations

variable {ac : Term → Term → Ordering}

theorem addPrin_of_ne_zero {a r : Term} (h : r ≠ .zero) :
    addPrin ac a r = if cmpA ac a r.head = .lt then r else .add a r := by
  cases r <;> simp_all [addPrin]

theorem addT_of_isPrincipal {α : Term} (h : α.isPrincipal) (β : Term) :
    addT ac α β = addPrin ac α β := by
  cases α <;> simp_all [addT, isPrincipal]

theorem fixedBy_of_isAtom {x y : Term} (h : y.isAtom) :
    fixedBy ac x y = (cmpA ac x y == .lt) := by
  cases y <;> simp_all [fixedBy, isAtom]

theorem logT_phi_of_ne {β : Term} (hβ : β ≠ .zero) (γ : Term) :
    logT (.phi β γ) = .phi β γ := by
  cases β <;> simp_all [logT]

theorem logT_of_isAtom {p : Term} (h : p.isAtom) : logT p = p := by
  cases p <;> simp_all [logT, isAtom]

theorem mulAtom_of_isPrincipal {p : Term} (h : p.isPrincipal) (L : Term) :
    mulAtom ac L p = opowT ac (addT ac L (logT p)) := by
  cases p <;> simp_all [mulAtom, isPrincipal]

theorem thetaTT_of_isPrincipal {p : Term} (h : p.isPrincipal) (L ξ : Term) :
    thetaTT ac L p ξ = phiNT ac (logT p) (mulAtom ac L ξ) := by
  cases p <;> simp_all [thetaTT, isPrincipal]

end Equations

/-! ### Atom sets -/

/-- `ac` compares the atoms of `S` as `ι` does. -/
def Agree (ac : Term → Term → Ordering) (ι : Term → Ordinal.{u}) (S : Set Term) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ac A B = compare (ι A) (ι B)

/-- Every atom of α is in `S`. -/
def AtomsIn (S : Set Term) (α : Term) : Prop := ∀ A ∈ α.atoms, A ∈ S

section AtomSets

variable {S : Set Term}

@[simp] theorem atomsIn_zero : AtomsIn S .zero := by simp [AtomsIn, atoms]

@[simp] theorem atomsIn_add {a b : Term} : AtomsIn S (.add a b) ↔ AtomsIn S a ∧ AtomsIn S b := by
  simp [AtomsIn, atoms, or_imp, forall_and]

@[simp] theorem atomsIn_phi {a b : Term} : AtomsIn S (.phi a b) ↔ AtomsIn S a ∧ AtomsIn S b := by
  simp [AtomsIn, atoms, or_imp, forall_and]

theorem atomsIn_of_isAtom {A : Term} (h : A.isAtom) : AtomsIn S A ↔ A ∈ S := by
  simp [AtomsIn, atoms_of_isAtom h]

theorem atomsIn_head {r : Term} (h : AtomsIn S r) : AtomsIn S r.head :=
  fun A hA ↦ h A (atoms_head_subset r A hA)

theorem atomsIn_logT {p : Term} (h : AtomsIn S p) : AtomsIn S (logT p) := by
  rcases kind_cases p with rfl | ⟨a, b, rfl⟩ | ⟨b, g, rfl⟩ | hA
  · simp [logT]
  · simpa [logT] using h
  · by_cases hb : b = .zero
    · subst hb
      exact (atomsIn_phi.1 h).2
    · rwa [logT_phi_of_ne hb]
  · rwa [logT_of_isAtom hA]

end AtomSets

/-! ### Correctness -/

section Semantics

variable {ι : Term → Ordinal.{u}}

theorem eval_eq_head_add (r : Term) : ∃ t, r.eval ι = r.head.eval ι + t := by
  cases r with
  | add r1 r2 => exact ⟨r2.eval ι, by simp [head]⟩
  | _ => exact ⟨0, by simp [head]⟩

theorem isPrincipal_head {r : Term} (hr : r.NF ι) (h0 : r ≠ .zero) : r.head.isPrincipal := by
  rcases kind_cases r with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · exact absurd rfl h0
  · simp only [NF] at hr
    simpa [head] using hr.1
  · simp [head, isPrincipal]
  · rw [head_of_not_add (fun a b h ↦ by simp [h, isAtom] at hA)]
    exact isPrincipal_of_isAtom hA

theorem one_spec : one.eval ι = 1 ∧ one.NF ι := by
  refine ⟨by simp [one, veblen_zero_apply], ?_⟩
  simp only [one, NF, eval_zero, true_and]
  rw [veblen_zero_apply, opow_zero]
  exact ⟨zero_lt_one, zero_lt_one⟩

variable (hι : ∀ A : Term, A.isAtom → IsStronglyCritical (ι A))
  {ac : Term → Term → Ordering} {S : Set Term} (hag : Agree ac ι S)

include hι

omit hι in
include hag in
theorem cmpA_eq_of_agree (hι : ∀ A : Term, A.isAtom → IsStronglyCritical (ι A)) {α β : Term}
    (hα : α.NF ι) (hβ : β.NF ι) (hαS : AtomsIn S α) (hβS : AtomsIn S β) :
    cmpA ac α β = compare (α.eval ι) (β.eval ι) :=
  cmpA_eq_compare hι ac hα hβ (fun A hA B hB ↦ hag A (hαS A hA) B (hβS B hB))

include hag

theorem addPrin_spec {a r : Term} (ha : a.isPrincipal) (haN : a.NF ι) (hrN : r.NF ι)
    (haS : AtomsIn S a) (hrS : AtomsIn S r) :
    (addPrin ac a r).eval ι = a.eval ι + r.eval ι ∧ (addPrin ac a r).NF ι ∧
      AtomsIn S (addPrin ac a r) := by
  by_cases h0 : r = .zero
  · subst h0
    simp [addPrin, haN, haS]
  · rw [addPrin_of_ne_zero h0,
      cmpA_eq_of_agree hag hι haN (NF_head hrN) haS (atomsIn_head hrS)]
    by_cases hlt : a.eval ι < r.head.eval ι
    · rw [if_pos (compare_lt_iff_lt.2 hlt)]
      refine ⟨?_, hrN, hrS⟩
      obtain ⟨t, ht⟩ := eval_eq_head_add (ι := ι) r
      have hp := isPrincipal_eval hι (isPrincipal_head hrN h0)
      rw [ht, ← add_assoc, isPrincipal_add_iff_add_left_eq_self.1 hp _ hlt]
    · rw [if_neg (fun h ↦ hlt (compare_lt_iff_lt.1 h))]
      refine ⟨by simp, ?_, by simp [haS, hrS]⟩
      simp only [NF]
      exact ⟨ha, haN, hrN, h0, by rw [headVal_eq_eval_head]; exact not_lt.1 hlt⟩

theorem addT_spec {α β : Term} (hα : α.NF ι) (hβ : β.NF ι) (hαS : AtomsIn S α)
    (hβS : AtomsIn S β) :
    (addT ac α β).eval ι = α.eval ι + β.eval ι ∧ (addT ac α β).NF ι ∧
      AtomsIn S (addT ac α β) := by
  rcases kind_cases α with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hA
  · simp [addT, hβ, hβS]
  · have hα' := hα
    simp only [NF] at hα'
    rw [atomsIn_add] at hαS
    obtain ⟨h1, h2, h3⟩ := addT_spec hα'.2.2.1 hβ hαS.2 hβS
    obtain ⟨k1, k2, k3⟩ := addPrin_spec hι hag hα'.1 hα'.2.1 h2 hαS.1 h3
    simp only [addT]
    exact ⟨by rw [k1, h1, eval_add, add_assoc], k2, k3⟩
  · rw [addT_of_isPrincipal (by simp [isPrincipal])]
    exact addPrin_spec hι hag (by simp [isPrincipal]) hα hβ hαS hβS
  · rw [addT_of_isPrincipal (isPrincipal_of_isAtom hA)]
    exact addPrin_spec hι hag (isPrincipal_of_isAtom hA) hα hβ hαS hβS
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem phiNT_spec {x y : Term} (hx : x.NF ι) (hy : y.NF ι) (hxS : AtomsIn S x)
    (hyS : AtomsIn S y) :
    (phiNT ac x y).eval ι = veblen (x.eval ι) (y.eval ι) ∧ (phiNT ac x y).NF ι ∧
      AtomsIn S (phiNT ac x y) := by
  unfold phiNT
  by_cases h1 : y = .zero ∧ x.isAtom
  · rw [if_pos h1]
    obtain ⟨rfl, hA⟩ := h1
    refine ⟨?_, hx, hxS⟩
    obtain ⟨o, ho⟩ := hι x hA
    rw [eval_zero, eval_of_isAtom ι hA, ho, veblen_gamma_zero]
  rw [if_neg h1]
  by_cases h2 : fixedBy ac x y
  · rw [if_pos h2]
    refine ⟨?_, hy, hyS⟩
    rcases kind_cases y with rfl | ⟨y1, y2, rfl⟩ | ⟨d, e, rfl⟩ | hA
    · simp [fixedBy, isAtom] at h2
    · simp [fixedBy, isAtom] at h2
    · have hy' := hy
      simp only [NF] at hy'
      simp only [fixedBy, beq_iff_eq] at h2
      rw [cmpA_eq_of_agree hag hι hx hy'.1 hxS (atomsIn_phi.1 hyS).1] at h2
      rw [eval_phi, veblen_veblen_of_lt (compare_lt_iff_lt.1 h2)]
    · rw [fixedBy_of_isAtom hA, beq_iff_eq,
        cmpA_eq_of_agree hag hι hx hy hxS hyS, eval_of_isAtom ι hA] at h2
      rw [eval_of_isAtom ι hA, (hι y hA).veblen_self (compare_lt_iff_lt.1 h2)]
  rw [if_neg h2]
  refine ⟨by simp, ?_, by simp [hxS, hyS]⟩
  simp only [NF]
  refine ⟨hx, hy, (lt_veblen_left_iff hι hx hy).2 h1,
    (lt_veblen_right_iff hι hx hy).2 ⟨fun hA hlt ↦ h2 ?_, fun δ ε he hlt ↦ h2 ?_⟩⟩
  · rw [fixedBy_of_isAtom hA, beq_iff_eq, cmpA_eq_of_agree hag hι hx hy hxS hyS]
    exact compare_lt_iff_lt.2 hlt
  · subst he
    have hy' := hy
    simp only [NF] at hy'
    simp only [fixedBy, beq_iff_eq]
    rw [cmpA_eq_of_agree hag hι hx hy'.1 hxS (atomsIn_phi.1 hyS).1]
    exact compare_lt_iff_lt.2 hlt

theorem opowT_spec {α : Term} (hα : α.NF ι) (hαS : AtomsIn S α) :
    (opowT ac α).eval ι = ω ^ α.eval ι ∧ (opowT ac α).NF ι ∧ AtomsIn S (opowT ac α) := by
  obtain ⟨h1, h2, h3⟩ := phiNT_spec hι hag (x := .zero) (by simp [NF]) hα atomsIn_zero hαS
  exact ⟨by rw [opowT, h1, eval_zero, veblen_zero_apply], h2, h3⟩

omit hag in
theorem logT_spec {p : Term} (hp : p.isPrincipal) (hN : p.NF ι) :
    ω ^ (logT p).eval ι = p.eval ι ∧ (logT p).NF ι := by
  rcases kind_cases p with rfl | ⟨a, b, rfl⟩ | ⟨b, g, rfl⟩ | hA
  · simp [isPrincipal] at hp
  · simp [isPrincipal] at hp
  · have hN' := hN
    simp only [NF] at hN'
    by_cases hb : b = .zero
    · subst hb
      exact ⟨by simp [logT, veblen_zero_apply], hN'.2.1⟩
    · rw [logT_phi_of_ne hb]
      refine ⟨?_, hN⟩
      rw [eval_phi, ← veblen_zero_apply, veblen_veblen_of_lt (eval_pos hι hN'.1 hb)]
  · rw [logT_of_isAtom hA, eval_of_isAtom ι hA]
    exact ⟨(hι p hA).omega0_opow, hN⟩

theorem mulAtom_spec_prin {L p : Term} (hL : L.isAtom) (hLS : L ∈ S) (hp : p.isPrincipal)
    (hN : p.NF ι) (hpS : AtomsIn S p) :
    (mulAtom ac L p).eval ι = ι L * p.eval ι ∧ (mulAtom ac L p).NF ι ∧
      AtomsIn S (mulAtom ac L p) := by
  rw [mulAtom_of_isPrincipal hp]
  obtain ⟨e1, e2⟩ := logT_spec hι hp hN
  obtain ⟨h1, h2, h3⟩ := addT_spec hι hag (NF_of_isAtom (ι := ι) hL) e2
    ((atomsIn_of_isAtom hL).2 hLS) (atomsIn_logT hpS)
  obtain ⟨k1, k2, k3⟩ := opowT_spec hι hag h2 h3
  refine ⟨?_, k2, k3⟩
  rw [k1, h1, opow_add, e1, eval_of_isAtom ι hL, (hι L hL).omega0_opow]

theorem mulAtom_spec {L ξ : Term} (hL : L.isAtom) (hLS : L ∈ S) (hξ : ξ.NF ι)
    (hξS : AtomsIn S ξ) :
    (mulAtom ac L ξ).eval ι = ι L * ξ.eval ι ∧ (mulAtom ac L ξ).NF ι ∧
      AtomsIn S (mulAtom ac L ξ) := by
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [mulAtom, NF]
  · have hξ' := hξ
    simp only [NF] at hξ'
    rw [atomsIn_add] at hξS
    obtain ⟨h1, h2, h3⟩ := mulAtom_spec hL hLS hξ'.2.1 hξS.1
    obtain ⟨k1, k2, k3⟩ := mulAtom_spec hL hLS hξ'.2.2.1 hξS.2
    obtain ⟨l1, l2, l3⟩ := addT_spec hι hag h2 k2 h3 k3
    simp only [mulAtom]
    exact ⟨by rw [l1, h1, k1, eval_add, mul_add], l2, l3⟩
  · exact mulAtom_spec_prin hι hag hL hLS (by simp [isPrincipal]) hξ hξS
  · exact mulAtom_spec_prin hι hag hL hLS (isPrincipal_of_isAtom hA) hξ hξS
termination_by ξ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem powAtom_spec {L ξ : Term} (hL : L.isAtom) (hLS : L ∈ S) (hξ : ξ.NF ι)
    (hξS : AtomsIn S ξ) :
    (powAtom ac L ξ).eval ι = ι L ^ ξ.eval ι ∧ (powAtom ac L ξ).NF ι ∧
      AtomsIn S (powAtom ac L ξ) := by
  obtain ⟨h1, h2, h3⟩ := mulAtom_spec hι hag hL hLS hξ hξS
  obtain ⟨k1, k2, k3⟩ := opowT_spec hι hag h2 h3
  exact ⟨by rw [powAtom, k1, h1, opow_mul, (hι L hL).omega0_opow], k2, k3⟩

omit hag in
/-- log_ω of a sum in normal form is the exponent of its first summand. -/
theorem log_eval_add {p r : Term} (hN : (Term.add p r).NF ι) :
    log ω (p.eval ι + r.eval ι) = (logT p).eval ι := by
  have hN' := hN
  simp only [NF] at hN'
  obtain ⟨e1, -⟩ := logT_spec hι hN'.1 hN'.2.1
  have hpos : p.eval ι + r.eval ι ≠ 0 :=
    (lt_of_lt_of_le (eval_pos hι hN'.2.1 (ne_zero_of_isPrincipal hN'.1)) le_self_add).ne'
  rw [log_eq_iff one_lt_omega0 hpos]
  have hP := isPrincipal_add_omega0_opow ((logT p).eval ι + 1)
  have hlt : p.eval ι < ω ^ ((logT p).eval ι + 1) := by
    rw [← e1]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)
  exact ⟨e1 ▸ le_self_add, hP hlt (tail_lt hN _ hP hlt)⟩

theorem thetaTT_spec_prin {L p ξ : Term} (hL : L.isAtom) (hLS : L ∈ S) (hp : p.isPrincipal)
    (hb : p.NF ι) (hξ : ξ.NF ι) (hbS : AtomsIn S p) (hξS : AtomsIn S ξ) :
    (thetaTT ac L p ξ).eval ι = thetaT (ι L) (p.eval ι) (ξ.eval ι) ∧
      (thetaTT ac L p ξ).NF ι ∧ AtomsIn S (thetaTT ac L p ξ) := by
  rw [thetaTT_of_isPrincipal hp]
  obtain ⟨e1, e2⟩ := logT_spec hι hp hb
  obtain ⟨k1, k2, k3⟩ := mulAtom_spec hι hag hL hLS hξ hξS
  obtain ⟨l1, l2, l3⟩ := phiNT_spec hι hag e2 k2 (atomsIn_logT hbS) k3
  refine ⟨?_, l2, l3⟩
  have hne : p.eval ι ≠ 0 := (eval_pos hι hb (ne_zero_of_isPrincipal hp)).ne'
  rw [l1, k1, thetaT_of_ne_zero hne, ← e1, log_opow one_lt_omega0, e1, Ordinal.sub_self,
    thetaT_zero_left, phiT]

theorem thetaTT_spec {L b ξ : Term} (hL : L.isAtom) (hLS : L ∈ S) (hb : b.NF ι) (hξ : ξ.NF ι)
    (hbS : AtomsIn S b) (hξS : AtomsIn S ξ) :
    (thetaTT ac L b ξ).eval ι = thetaT (ι L) (b.eval ι) (ξ.eval ι) ∧
      (thetaTT ac L b ξ).NF ι ∧ AtomsIn S (thetaTT ac L b ξ) := by
  rcases kind_cases b with rfl | ⟨p, r, rfl⟩ | ⟨a, c, rfl⟩ | hA
  · simp [thetaTT, hξ, hξS]
  · have hb' := hb
    simp only [NF] at hb'
    rw [atomsIn_add] at hbS
    obtain ⟨h1, h2, h3⟩ := thetaTT_spec hL hLS hb'.2.2.1 hξ hbS.2 hξS
    obtain ⟨k1, k2, k3⟩ := mulAtom_spec hι hag hL hLS h2 h3
    obtain ⟨e1, e2⟩ := logT_spec hι hb'.1 hb'.2.1
    obtain ⟨l1, l2, l3⟩ := phiNT_spec hι hag e2 k2 (atomsIn_logT hbS.1) k3
    simp only [thetaTT]
    refine ⟨?_, l2, l3⟩
    have hne : (Term.add p r).eval ι ≠ 0 := (eval_pos hι hb (by simp)).ne'
    rw [l1, k1, h1, thetaT_of_ne_zero hne, eval_add, log_eval_add hι hb, e1,
      Ordinal.add_sub_cancel, phiT]
  · exact thetaTT_spec_prin hι hag hL hLS (by simp [isPrincipal]) hb hξ hbS hξS
  · exact thetaTT_spec_prin hι hag hL hLS (isPrincipal_of_isAtom hA) hb hξ hbS hξS
termination_by b.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

end Semantics

end Term

end PiNColl
