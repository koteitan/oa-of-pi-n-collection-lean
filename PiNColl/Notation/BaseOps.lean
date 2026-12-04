import PiNColl.Notation.Ops
import PiNColl.Theta.Segment

/-!
# The base-Λ notions of Definition 3.2 on terms

For an atom L with value Λ, computable versions of log_Λ, hd, tl and the segments of
Definition 3.2 on terms in normal form:

* `Term.divAtom ac L e`: e / Λ.
* `Term.logW ξ`: log_ω ξ, the exponent of the first summand.
* `Term.logAtom ac L ξ`: log_Λ ξ = log_ω ξ / Λ.
* `Term.hdT ac L ξ`: hd(ξ) = Λ^{log_Λ ξ}.
* `Term.tlT ac L ξ`: tl(ξ), the hd of the last summand.
* `Term.segsT ac L ξ`: the list of segments of ξ.

`Term.segsT_spec` shows that μ is a segment of the value of ξ iff μ is the value of a term
in `segsT ac L ξ`.
-/

namespace PiNColl

open Ordinal

universe u

namespace Term

/-! ### Definitions -/

/-- -Λ + x for x ≥ Λ: a first summand equal to Λ is dropped, a larger one absorbs Λ. -/
def subLeftAtom (ac : Term → Term → Ordering) (L x : Term) : Term :=
  match x with
  | .add h t => if cmpA ac h L = .eq then t else .add h t
  | x => if cmpA ac x L = .eq then .zero else x

/-- p / Λ = ω^{-Λ + e} for p = ω^e with e ≥ Λ. -/
def divPrin (ac : Term → Term → Ordering) (L p : Term) : Term :=
  opowT ac (subLeftAtom ac L (logT p))

/-- e / Λ: the summands ω^x with x ≥ Λ are divided, the others are below Λ and dropped. -/
def divAtom (ac : Term → Term → Ordering) (L : Term) : Term → Term
  | .zero => .zero
  | .add p rest =>
      if cmpA ac (logT p) L = .lt then .zero else addT ac (divPrin ac L p) (divAtom ac L rest)
  | p => if cmpA ac (logT p) L = .lt then .zero else divPrin ac L p

/-- log_ω ξ: the exponent of the first summand. -/
def logW : Term → Term
  | .add p _ => logT p
  | p => logT p

/-- log_Λ ξ = log_ω ξ / Λ. -/
def logAtom (ac : Term → Term → Ordering) (L ξ : Term) : Term := divAtom ac L (logW ξ)

/-- hd(ξ) = Λ^{log_Λ ξ} (Definition 3.2). -/
def hdT (ac : Term → Term → Ordering) (L ξ : Term) : Term := powAtom ac L (logAtom ac L ξ)

/-- tl(ξ) (Definition 3.2): the hd of the last summand, and tl(0) = 1. -/
def tlT (ac : Term → Term → Ordering) (L : Term) : Term → Term
  | .zero => one
  | .add _ rest => tlT ac L rest
  | p => hdT ac L p

/-- The segments of ξ (Definition 3.2): 0, the first summand p when the rest is below tl(p),
and p + μ' for the non-zero segments μ' of the rest. -/
def segsT (ac : Term → Term → Ordering) (L : Term) : Term → List Term
  | .zero => [.zero]
  | .add p rest => .zero :: ((if cmpA ac rest (tlT ac L p) = .lt then [p] else []) ++
      ((segsT ac L rest).filter (fun m ↦ m != .zero)).map (Term.add p))
  | p => [.zero, p]

/-! ### Equations -/

section Equations

variable {ac : Term → Term → Ordering}

theorem subLeftAtom_of_isPrincipal {x : Term} (h : x.isPrincipal) (L : Term) :
    subLeftAtom ac L x = if cmpA ac x L = .eq then .zero else x := by
  cases x <;> simp_all [subLeftAtom, isPrincipal]

theorem divAtom_of_isPrincipal {p : Term} (h : p.isPrincipal) (L : Term) :
    divAtom ac L p = if cmpA ac (logT p) L = .lt then .zero else divPrin ac L p := by
  cases p <;> simp_all [divAtom, isPrincipal]

theorem logW_of_not_add {p : Term} (h : ∀ a b, p ≠ .add a b) : logW p = logT p := by
  cases p <;> simp_all [logW]

theorem tlT_of_isPrincipal {p : Term} (h : p.isPrincipal) (L : Term) :
    tlT ac L p = hdT ac L p := by
  cases p <;> simp_all [tlT, isPrincipal]

theorem segsT_of_isPrincipal {p : Term} (h : p.isPrincipal) (L : Term) :
    segsT ac L p = [.zero, p] := by
  cases p <;> simp_all [segsT, isPrincipal]

theorem mem_segsT_add {L p r m : Term} : m ∈ segsT ac L (.add p r) ↔
    m = .zero ∨ (m = p ∧ cmpA ac r (tlT ac L p) = .lt) ∨
      ∃ m' ∈ segsT ac L r, m' ≠ .zero ∧ m = .add p m' := by
  simp only [segsT, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne,
    ne_eq]
  by_cases h : cmpA ac r (tlT ac L p) = .lt
  · simp only [h, if_true, List.mem_singleton, and_true]
    constructor
    · rintro (h1 | h1 | ⟨a, ⟨ha, ha0⟩, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨a, ha, ha0, rfl⟩)
    · rintro (h1 | h1 | ⟨a, ha, ha0, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨a, ⟨ha, ha0⟩, rfl⟩)
  · simp only [h, if_false, List.not_mem_nil, false_or, and_false]
    constructor
    · rintro (h1 | ⟨a, ⟨ha, ha0⟩, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨a, ha, ha0, rfl⟩
    · rintro (h1 | ⟨a, ha, ha0, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨a, ⟨ha, ha0⟩, rfl⟩

end Equations

theorem atomsIn_logW {S : Set Term} {ξ : Term} (h : AtomsIn S ξ) : AtomsIn S (logW ξ) := by
  by_cases hξ : ∃ a b, ξ = .add a b
  · obtain ⟨a, b, rfl⟩ := hξ
    exact atomsIn_logT (atomsIn_add.1 h).1
  · rw [logW_of_not_add (fun a b h ↦ hξ ⟨a, b, h⟩)]
    exact atomsIn_logT h

/-! ### Correctness -/

section Semantics

variable {ι : Term → Ordinal.{u}} (hι : ∀ A : Term, A.isAtom → IsStronglyCritical (ι A))
  {ac : Term → Term → Ordering} {S : Set Term} (hag : Agree ac ι S)
  {L : Term} (hL : L.isAtom) (hLS : L ∈ S)

include hι

omit hι in
theorem eval_logT_eq {p : Term} (hι : ∀ A : Term, A.isAtom → IsStronglyCritical (ι A))
    (hp : p.isPrincipal) (hN : p.NF ι) : p.eval ι = ω ^ (logT p).eval ι :=
  (logT_spec hι hp hN).1.symm

theorem logW_spec {ξ : Term} (hN : ξ.NF ι) :
    (logW ξ).eval ι = log ω (ξ.eval ι) ∧ (logW ξ).NF ι := by
  by_cases hp : ξ.isPrincipal
  · rw [logW_of_not_add (not_add_of_isPrincipal hp)]
    obtain ⟨e1, e2⟩ := logT_spec hι hp hN
    exact ⟨by rw [← e1, log_opow one_lt_omega0], e2⟩
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [logW, logT, NF, log_zero_right]
  · have hN' := hN
    simp only [NF] at hN'
    exact ⟨by rw [logW, eval_add, log_eval_add hι hN], (logT_spec hι hN'.1 hN'.2.1).2⟩
  · exact absurd (by simp [isPrincipal]) hp
  · exact absurd (isPrincipal_of_isAtom hA) hp

include hL in
/-- The value of an atom L is additive principal. -/
theorem isPrincipal_atom : IsPrincipal (· + ·) (ι L) := (hι L hL).isPrincipal_add

include hag hL hLS

theorem subLeftAtom_spec_prin {x : Term} (hp : x.isPrincipal) (hx : x.NF ι)
    (hxS : AtomsIn S x) (hle : ι L ≤ x.eval ι) :
    ι L + (subLeftAtom ac L x).eval ι = x.eval ι ∧ (subLeftAtom ac L x).NF ι ∧
      AtomsIn S (subLeftAtom ac L x) := by
  rw [subLeftAtom_of_isPrincipal hp]
  have hc := cmpA_eq_of_agree hag hι hx (NF_of_isAtom hL) hxS ((atomsIn_of_isAtom hL).2 hLS)
  rw [eval_of_isAtom ι hL] at hc
  by_cases heq : x.eval ι = ι L
  · rw [hc, if_pos (compare_eq_iff_eq.2 heq)]
    exact ⟨by rw [eval_zero, add_zero, heq], by simp [NF], atomsIn_zero⟩
  · rw [hc, if_neg (fun h' ↦ heq (compare_eq_iff_eq.1 h'))]
    have hlt : ι L < x.eval ι := lt_of_le_of_ne hle (Ne.symm heq)
    exact ⟨isPrincipal_add_iff_add_left_eq_self.1 (isPrincipal_eval hι hp) _ hlt, hx, hxS⟩

theorem subLeftAtom_spec {x : Term} (hx : x.NF ι) (hxS : AtomsIn S x) (hle : ι L ≤ x.eval ι) :
    ι L + (subLeftAtom ac L x).eval ι = x.eval ι ∧ (subLeftAtom ac L x).NF ι ∧
      AtomsIn S (subLeftAtom ac L x) := by
  rcases kind_cases x with rfl | ⟨h, t, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · exact absurd hle (not_le.2 (by simpa using (hι L hL).pos))
  · have hx' := hx
    simp only [NF] at hx'
    rw [atomsIn_add] at hxS
    have hc := cmpA_eq_of_agree hag hι hx'.2.1 (NF_of_isAtom hL) hxS.1
      ((atomsIn_of_isAtom hL).2 hLS)
    rw [eval_of_isAtom ι hL] at hc
    simp only [subLeftAtom]
    by_cases heq : h.eval ι = ι L
    · rw [hc, if_pos (compare_eq_iff_eq.2 heq)]
      exact ⟨by rw [eval_add, heq], hx'.2.2.1, hxS.2⟩
    · rw [hc, if_neg (fun h' ↦ heq (compare_eq_iff_eq.1 h'))]
      have hlt : ι L < h.eval ι := by
        refine lt_of_le_of_ne ?_ (Ne.symm heq)
        by_contra hgt
        have hlt' : (Term.add h t).eval ι < ι L :=
          eval_lt_of_headVal_lt hx (isPrincipal_atom hι hL) (by simpa [headVal] using not_le.1 hgt)
        exact absurd hle (not_le.2 hlt')
      refine ⟨?_, hx, by simp [hxS]⟩
      rw [eval_add, ← add_assoc,
        isPrincipal_add_iff_add_left_eq_self.1 (isPrincipal_eval hι hx'.1) _ hlt]
  · exact subLeftAtom_spec_prin hι hag hL hLS (by simp [isPrincipal]) hx hxS hle
  · exact subLeftAtom_spec_prin hι hag hL hLS (isPrincipal_of_isAtom hA) hx hxS hle

theorem divPrin_spec {p : Term} (hp : p.isPrincipal) (hN : p.NF ι) (hpS : AtomsIn S p)
    (hle : ι L ≤ (logT p).eval ι) :
    ι L * (divPrin ac L p).eval ι = p.eval ι ∧ (divPrin ac L p).NF ι ∧
      AtomsIn S (divPrin ac L p) := by
  obtain ⟨e1, e2⟩ := logT_spec hι hp hN
  obtain ⟨s1, s2, s3⟩ := subLeftAtom_spec hι hag hL hLS e2 (atomsIn_logT hpS) hle
  obtain ⟨k1, k2, k3⟩ := opowT_spec hι hag s2 s3
  refine ⟨?_, k2, k3⟩
  rw [divPrin, k1]
  conv_lhs => rw [← (hι L hL).omega0_opow]
  rw [← opow_add, s1, e1]

theorem divAtom_spec_prin {p : Term} (hp : p.isPrincipal) (hN : p.NF ι) (hpS : AtomsIn S p) :
    (divAtom ac L p).eval ι = p.eval ι / ι L ∧ (divAtom ac L p).NF ι ∧
      AtomsIn S (divAtom ac L p) := by
  obtain ⟨e1, e2⟩ := logT_spec hι hp hN
  have hc := cmpA_eq_of_agree hag hι e2 (NF_of_isAtom hL) (atomsIn_logT hpS)
    ((atomsIn_of_isAtom hL).2 hLS)
  rw [eval_of_isAtom ι hL] at hc
  rw [divAtom_of_isPrincipal hp]
  by_cases hlt : (logT p).eval ι < ι L
  · rw [hc, if_pos (compare_lt_iff_lt.2 hlt)]
    refine ⟨?_, by simp [NF], atomsIn_zero⟩
    have hpL : p.eval ι < ι L := by
      rw [← e1]
      conv_rhs => rw [← (hι L hL).omega0_opow]
      exact (opow_lt_opow_iff_right one_lt_omega0).2 hlt
    rw [eval_zero, div_eq_zero_of_lt hpL]
  · rw [hc, if_neg (fun h ↦ hlt (compare_lt_iff_lt.1 h))]
    obtain ⟨d1, d2, d3⟩ := divPrin_spec hι hag hL hLS hp hN hpS (not_lt.1 hlt)
    exact ⟨by rw [← d1, mul_div_cancel _ (hι L hL).pos.ne'], d2, d3⟩

theorem divAtom_spec {e : Term} (hN : e.NF ι) (heS : AtomsIn S e) :
    (divAtom ac L e).eval ι = e.eval ι / ι L ∧ (divAtom ac L e).NF ι ∧
      AtomsIn S (divAtom ac L e) := by
  rcases kind_cases e with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [divAtom, NF, Ordinal.zero_div]
  · have hN' := hN
    simp only [NF] at hN'
    rw [atomsIn_add] at heS
    obtain ⟨e1, e2⟩ := logT_spec hι hN'.1 hN'.2.1
    have hc := cmpA_eq_of_agree hag hι e2 (NF_of_isAtom hL) (atomsIn_logT heS.1)
      ((atomsIn_of_isAtom hL).2 hLS)
    rw [eval_of_isAtom ι hL] at hc
    simp only [divAtom]
    by_cases hlt : (logT p).eval ι < ι L
    · rw [hc, if_pos (compare_lt_iff_lt.2 hlt)]
      refine ⟨?_, by simp [NF], atomsIn_zero⟩
      have hpL : p.eval ι < ι L := by
        rw [← e1]
        conv_rhs => rw [← (hι L hL).omega0_opow]
        exact (opow_lt_opow_iff_right one_lt_omega0).2 hlt
      have heL : (Term.add p r).eval ι < ι L :=
        eval_lt_of_headVal_lt hN (isPrincipal_atom hι hL) (by simpa [headVal] using hpL)
      rw [eval_zero, div_eq_zero_of_lt heL]
    · rw [hc, if_neg (fun h ↦ hlt (compare_lt_iff_lt.1 h))]
      obtain ⟨d1, d2, d3⟩ := divPrin_spec hι hag hL hLS hN'.1 hN'.2.1 heS.1 (not_lt.1 hlt)
      obtain ⟨r1, r2, r3⟩ := divAtom_spec hN'.2.2.1 heS.2
      obtain ⟨a1, a2, a3⟩ := addT_spec hι hag d2 r2 d3 r3
      refine ⟨?_, a2, a3⟩
      rw [a1, r1, eval_add, ← d1, mul_add_div _ (hι L hL).pos.ne']
  · exact divAtom_spec_prin hι hag hL hLS (by simp [isPrincipal]) hN heS
  · exact divAtom_spec_prin hι hag hL hLS (isPrincipal_of_isAtom hA) hN heS
termination_by e.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem logAtom_spec {ξ : Term} (hN : ξ.NF ι) (hξS : AtomsIn S ξ) :
    (logAtom ac L ξ).eval ι = log (ι L) (ξ.eval ι) ∧ (logAtom ac L ξ).NF ι ∧
      AtomsIn S (logAtom ac L ξ) := by
  obtain ⟨w1, w2⟩ := logW_spec hι hN
  obtain ⟨d1, d2, d3⟩ := divAtom_spec hι hag hL hLS w2 (atomsIn_logW hξS)
  exact ⟨by rw [logAtom, d1, w1, log_eq_log_omega0_div (hι L hL)], d2, d3⟩

theorem hdT_spec {ξ : Term} (hN : ξ.NF ι) (hξS : AtomsIn S ξ) :
    (hdT ac L ξ).eval ι = hd (ι L) (ξ.eval ι) ∧ (hdT ac L ξ).NF ι ∧
      AtomsIn S (hdT ac L ξ) := by
  obtain ⟨l1, l2, l3⟩ := logAtom_spec hι hag hL hLS hN hξS
  obtain ⟨p1, p2, p3⟩ := powAtom_spec hι hag hL hLS l2 l3
  exact ⟨by rw [hdT, p1, l1, hd], p2, p3⟩

omit hag hLS in
/-- For p + r in normal form, p + r < Λ^{log_Λ p + 1}. -/
theorem eval_add_lt_opow_log_succ {p r : Term} (hN : (Term.add p r).NF ι) :
    p.eval ι + r.eval ι < ι L ^ (log (ι L) (p.eval ι) + 1) := by
  have hN' := hN
  simp only [NF] at hN'
  have hΛ := hι L hL
  have hpow : ι L ^ (log (ι L) (p.eval ι) + 1) =
      ω ^ (ι L * (log (ι L) (p.eval ι) + 1)) := by rw [opow_mul, hΛ.omega0_opow]
  have hP : IsPrincipal (· + ·) (ι L ^ (log (ι L) (p.eval ι) + 1)) := by
    rw [hpow]
    exact isPrincipal_add_omega0_opow _
  have hlt : p.eval ι < ι L ^ (log (ι L) (p.eval ι) + 1) := by
    have h := lt_opow_succ_log_self hΛ.one_lt (p.eval ι)
    rwa [Order.succ_eq_add_one] at h
  exact hP hlt (tail_lt hN _ hP hlt)

omit hag hLS in
theorem opow_log_dvd_eval {p : Term} (hp : p.isPrincipal) (hN : p.NF ι) :
    ι L ^ log (ι L) (p.eval ι) ∣ p.eval ι := by
  rw [eval_logT_eq hι hp hN]
  exact opow_log_dvd_omega0_opow (hι L hL) _

theorem tlT_spec {ξ : Term} (hN : ξ.NF ι) (hξS : AtomsIn S ξ) :
    (tlT ac L ξ).eval ι = tl (ι L) (ξ.eval ι) ∧ (tlT ac L ξ).NF ι ∧
      AtomsIn S (tlT ac L ξ) := by
  by_cases hp : ξ.isPrincipal
  · rw [tlT_of_isPrincipal hp]
    obtain ⟨h1, h2, h3⟩ := hdT_spec hι hag hL hLS hN hξS
    exact ⟨by rw [h1, tl_of_dvd (opow_log_dvd_eval hι hL hp hN)], h2, h3⟩
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp only [tlT]
    exact ⟨by rw [one_spec.1, eval_zero, tl_zero], one_spec.2, by simp [one]⟩
  · have hN' := hN
    simp only [NF] at hN'
    rw [atomsIn_add] at hξS
    obtain ⟨t1, t2, t3⟩ := tlT_spec hN'.2.2.1 hξS.2
    refine ⟨?_, t2, t3⟩
    have hp0 : p.eval ι ≠ 0 := (eval_pos hι hN'.2.1 (ne_zero_of_isPrincipal hN'.1)).ne'
    rw [tlT, t1, eval_add,
      tl_add_of_dvd (hι L hL).one_lt (eval_pos hι hN'.2.2.1 hN'.2.2.2.1).ne' ?_]
    rw [log_add_eq (hι L hL).one_lt hp0 (eval_add_lt_opow_log_succ hι hL hN)]
    exact opow_log_dvd_eval hι hL hN'.1 hN'.2.1
  · exact absurd (by simp [isPrincipal]) hp
  · exact absurd (isPrincipal_of_isAtom hA) hp
termination_by ξ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem segsT_spec {ξ : Term} (hN : ξ.NF ι) (hξS : AtomsIn S ξ) :
    (∀ m ∈ segsT ac L ξ, m.NF ι ∧ AtomsIn S m ∧ (m = .zero ∨ m.head = ξ.head)) ∧
      ∀ μ, IsSegment (ι L) μ (ξ.eval ι) ↔ ∃ m ∈ segsT ac L ξ, m.eval ι = μ := by
  have hΛ := (hι L hL).one_lt
  by_cases hp : ξ.isPrincipal
  · rw [segsT_of_isPrincipal hp]
    refine ⟨fun m hm ↦ ?_, fun μ ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨by simp [NF], atomsIn_zero, Or.inl rfl⟩
      · exact ⟨hN, hξS, Or.inr rfl⟩
    · rw [isSegment_of_isPrincipal_iff hΛ (isPrincipal_eval hι hp)]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        eval_zero]
      constructor
      · rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm]
      · rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm]
  rcases kind_cases ξ with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · refine ⟨fun m hm ↦ ?_, fun μ ↦ ?_⟩
    · simp only [segsT, List.mem_singleton] at hm
      subst hm
      exact ⟨by simp [NF], atomsIn_zero, Or.inl rfl⟩
    · simp only [segsT, List.mem_singleton, exists_eq_left, eval_zero]
      constructor
      · rintro ⟨r, hr, -⟩
        exact ((Ordinal.add_eq_zero_iff.1 hr.symm).1).symm
      · rintro rfl
        exact isSegment_zero 0
  · have hN' := hN
    simp only [NF] at hN'
    rw [atomsIn_add] at hξS
    obtain ⟨A, B⟩ := segsT_spec hN'.2.2.1 hξS.2
    obtain ⟨t1, t2, t3⟩ := tlT_spec hι hag hL hLS hN'.2.1 hξS.1
    have hc := cmpA_eq_of_agree hag hι hN'.2.2.1 t2 hξS.2 t3
    rw [t1] at hc
    refine ⟨fun m hm ↦ ?_, fun μ ↦ ?_⟩
    · rcases mem_segsT_add.1 hm with rfl | ⟨rfl, -⟩ | ⟨m', hm', hm0, rfl⟩
      · exact ⟨by simp [NF], atomsIn_zero, Or.inl rfl⟩
      · exact ⟨hN'.2.1, hξS.1, Or.inr (by rw [head_of_not_add (not_add_of_isPrincipal hN'.1)]; rfl)⟩
      · obtain ⟨n1, n2, n3⟩ := A m' hm'
        refine ⟨?_, by simp [hξS.1, n2], Or.inr (by simp [head])⟩
        simp only [NF]
        refine ⟨hN'.1, hN'.2.1, n1, hm0, ?_⟩
        rw [headVal_eq_eval_head, n3.resolve_left hm0, ← headVal_eq_eval_head]
        exact hN'.2.2.2.2
    · rw [eval_add, isSegment_add_iff hΛ (isPrincipal_eval hι hN'.1)
        (eval_pos hι hN'.2.1 (ne_zero_of_isPrincipal hN'.1)).ne'
        (eval_add_lt_opow_log_succ hι hL hN) (opow_log_dvd_eval hι hL hN'.1 hN'.2.1)]
      constructor
      · rintro (rfl | ⟨rfl, h⟩ | ⟨μ', h0, hs, rfl⟩)
        · exact ⟨.zero, mem_segsT_add.2 (Or.inl rfl), eval_zero ι⟩
        · exact ⟨p, mem_segsT_add.2 (Or.inr (Or.inl ⟨rfl, by rw [hc]; exact compare_lt_iff_lt.2 h⟩)),
            rfl⟩
        · obtain ⟨m', hm', rfl⟩ := (B μ').1 hs
          have hm0 : m' ≠ .zero := fun h ↦ h0 (by rw [h, eval_zero])
          exact ⟨.add p m', mem_segsT_add.2 (Or.inr (Or.inr ⟨m', hm', hm0, rfl⟩)), eval_add ι _ _⟩
      · rintro ⟨m, hm, rfl⟩
        rcases mem_segsT_add.1 hm with rfl | ⟨rfl, h⟩ | ⟨m', hm', hm0, rfl⟩
        · exact Or.inl (eval_zero ι)
        · rw [hc] at h
          exact Or.inr (Or.inl ⟨rfl, compare_lt_iff_lt.1 h⟩)
        · refine Or.inr (Or.inr ⟨m'.eval ι, (eval_pos hι (A m' hm').1 hm0).ne',
            (B _).2 ⟨m', hm', rfl⟩, eval_add ι _ _⟩)
  · exact absurd (by simp [isPrincipal]) hp
  · exact absurd (isPrincipal_of_isAtom hA) hp
termination_by ξ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

end Semantics

end Term

end PiNColl
