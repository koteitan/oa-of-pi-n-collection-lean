import PiNColl.Notation.BaseOps
import PiNColl.Theta.FiniteFunction

/-!
# Definition 3.4 on terms: f <^c_Λ ξ

A finite function is given by the list of its pairs (c, f(c)), sorted by c. For an atom L with
value Λ:

* `Term.splitFin ac c` = (r, k) with c = r + k, ω ∣ r and k < ω.
* `Term.finDiff ac c' c`: `some n` when c' = c + n, and `none` when c' - c ≥ ω.
* `Term.thetaInvT ac L d ζ`: θ̃^{-d}(ζ; Λ) for d = c' - c given by `finDiff`.
* `Term.finLtT ac L l c ξ`: f <^c_Λ ξ of Definition 3.4.2.

`Term.finLtT_spec` shows that `finLtT` decides `FinLt` for the finite function
`Term.finFunOf ι l` of the list.
-/

namespace PiNColl

open Ordinal

open scoped Classical

universe u

namespace Term

/-! ### Definitions -/

/-- c = r + k: r is c without its trailing summands 1, and k is their number. -/
def splitFin (ac : Term → Term → Ordering) : Term → Term × ℕ
  | .zero => (.zero, 0)
  | .add p rest =>
      if (splitFin ac rest).1 = .zero then
        (if cmpA ac p one = .eq then (.zero, (splitFin ac rest).2 + 1)
          else (p, (splitFin ac rest).2))
      else (.add p (splitFin ac rest).1, (splitFin ac rest).2)
  | p => if cmpA ac p one = .eq then (.zero, 1) else (p, 0)

/-- For c < c': `some n` when c' = c + n, and `none` when c' - c ≥ ω. -/
def finDiff (ac : Term → Term → Ordering) (c' c : Term) : Option ℕ :=
  if cmpA ac (splitFin ac c).1 (splitFin ac c').1 = .eq then
    some ((splitFin ac c').2 - (splitFin ac c).2)
  else none

/-- θ̃^{-d}(ζ; Λ) for d given by `finDiff`: log_Λ^n(ζ) for d = n, and 0 for d ≥ ω. -/
def thetaInvT (ac : Term → Term → Ordering) (L : Term) : Option ℕ → Term → Term
  | some n, ζ => (logAtom ac L)^[n] ζ
  | none, _ => .zero

/-- f(c) for the list of pairs of f. -/
def lookupT (ac : Term → Term → Ordering) (c : Term) : List (Term × Term) → Term
  | [] => .zero
  | p :: rest => if cmpA ac p.1 c = .eq then p.2 else lookupT ac c rest

/-- The pairs of f with argument above c. -/
def aboveT (ac : Term → Term → Ordering) (c : Term) (l : List (Term × Term)) :
    List (Term × Term) :=
  l.filter (fun p ↦ cmpA ac p.1 c == .gt)

/-- f <^c_Λ ξ, with fc = f(c) and `a` the pairs of f above c in increasing order. -/
def finLtAux (ac : Term → Term → Ordering) (L : Term) :
    Term → Term → List (Term × Term) → Term → Bool
  | _, fc, [], ξ => fc == .zero || cmpA ac fc ξ == .lt
  | c, fc, p :: rest, ξ => (segsT ac L ξ).any fun μ ↦
      cmpA ac fc μ == .lt &&
        finLtAux ac L p.1 p.2 rest (thetaInvT ac L (finDiff ac p.1 c) (tlT ac L μ))

/-- f <^c_Λ ξ (Definition 3.4.2) for the list `l` of pairs of f. -/
def finLtT (ac : Term → Term → Ordering) (L : Term) (l : List (Term × Term)) (c ξ : Term) :
    Bool :=
  finLtAux ac L c (lookupT ac c l) (aboveT ac c l) ξ

/-! ### The finite function of a list of pairs -/

section FinFunOf

variable {ι : Term → Ordinal.{u}}

/-- The finite function with the pairs of `l`. -/
noncomputable def finFunOf (ι : Term → Ordinal.{u}) : List (Term × Term) → FinFun.{u}
  | [] => 0
  | p :: rest => (finFunOf ι rest).update (p.1.eval ι) (p.2.eval ι)

/-- The arguments of the pairs increase. -/
def KeysSorted (ι : Term → Ordinal.{u}) (l : List (Term × Term)) : Prop :=
  l.Pairwise (fun p q ↦ p.1.eval ι < q.1.eval ι)

/-- The pairs are sorted, in normal form, with non-zero values and atoms in `S`. -/
def PairsOK (ι : Term → Ordinal.{u}) (S : Set Term) (l : List (Term × Term)) : Prop :=
  KeysSorted ι l ∧
    ∀ p ∈ l, p.1.NF ι ∧ p.2.NF ι ∧ p.2 ≠ .zero ∧ AtomsIn S p.1 ∧ AtomsIn S p.2

theorem finFunOf_apply_of_forall_ne {l : List (Term × Term)} {y : Ordinal.{u}}
    (h : ∀ p ∈ l, p.1.eval ι ≠ y) : finFunOf ι l y = 0 := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rw [finFunOf, Finsupp.update_apply, if_neg (fun h' ↦ h p (by simp) h'.symm)]
    exact ih (fun q hq ↦ h q (by simp [hq]))

theorem finFunOf_apply_of_mem {l : List (Term × Term)} (hs : KeysSorted ι l)
    {p : Term × Term} (hp : p ∈ l) : finFunOf ι l (p.1.eval ι) = p.2.eval ι := by
  induction l with
  | nil => simp at hp
  | cons q rest ih =>
    rw [KeysSorted, List.pairwise_cons] at hs
    rw [finFunOf, Finsupp.update_apply]
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [if_pos rfl]
    · rw [if_neg (hs.1 p hp').ne', ih hs.2 hp']

theorem PairsOK.tail {S : Set Term} {p : Term × Term} {l : List (Term × Term)}
    (h : PairsOK ι S (p :: l)) : PairsOK ι S l :=
  ⟨(List.pairwise_cons.1 h.1).2, fun q hq ↦ h.2 q (by simp [hq])⟩

end FinFunOf

/-! ### Correctness -/

section Semantics

variable {ι : Term → Ordinal.{u}} (hι : ∀ A : Term, A.isAtom → IsStronglyCritical (ι A))
  {ac : Term → Term → Ordering} {S : Set Term} (hag : Agree ac ι S)
  {L : Term} (hL : L.isAtom) (hLS : L ∈ S)

include hι

theorem mem_support_finFunOf {l : List (Term × Term)} (hl : PairsOK ι S l) (y : Ordinal.{u}) :
    y ∈ (finFunOf ι l).support ↔ ∃ p ∈ l, p.1.eval ι = y := by
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h
    by_contra hn
    exact h (finFunOf_apply_of_forall_ne (fun p hp he ↦ hn ⟨p, hp, he⟩))
  · rintro ⟨p, hp, rfl⟩
    rw [finFunOf_apply_of_mem hl.1 hp]
    obtain ⟨-, h2, h3, -, -⟩ := hl.2 p hp
    exact (eval_pos hι h2 h3).ne'

omit hι in
theorem omega0_dvd_of_isPrincipal {x : Ordinal.{u}} (hp : IsPrincipal (· + ·) x) (h0 : x ≠ 0)
    (h1 : x ≠ 1) : ω ∣ x := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hp with h | ⟨e, rfl⟩
  · exact absurd h h0
  · have he : e ≠ 0 := by rintro rfl; exact h1 (opow_zero ω)
    have h := opow_dvd_opow ω (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 he))
    rwa [opow_one] at h

omit hι in
/-- R + m = R' + m' with ω ∣ R, R' and m, m' finite gives R = R'. -/
theorem eq_of_add_natCast_eq {R R' : Ordinal.{u}} {m m' : ℕ} (h : R + m = R' + m')
    (hR : ω ∣ R) (hR' : ω ∣ R') : R = R' := by
  obtain ⟨a, rfl⟩ := hR
  obtain ⟨a', rfl⟩ := hR'
  have h1 : (ω * a + m) / ω = (ω * a' + m') / ω := by rw [h]
  rw [mul_add_div _ omega0_ne_zero, mul_add_div _ omega0_ne_zero,
    div_eq_zero_of_lt (natCast_lt_omega0 _), div_eq_zero_of_lt (natCast_lt_omega0 _),
    add_zero, add_zero] at h1
  rw [h1]

include hag

theorem lookupT_spec {l : List (Term × Term)} (hl : PairsOK ι S l) {c : Term} (hc : c.NF ι)
    (hcS : AtomsIn S c) :
    (lookupT ac c l).eval ι = finFunOf ι l (c.eval ι) ∧ (lookupT ac c l).NF ι ∧
      AtomsIn S (lookupT ac c l) := by
  induction l with
  | nil => simp [lookupT, finFunOf, NF]
  | cons p rest ih =>
    obtain ⟨p1, p2, -, p4, p5⟩ := hl.2 p (by simp)
    have hcmp := cmpA_eq_of_agree hag hι p1 hc p4 hcS
    simp only [lookupT]
    by_cases he : p.1.eval ι = c.eval ι
    · rw [hcmp, if_pos (compare_eq_iff_eq.2 he)]
      exact ⟨by rw [← he, finFunOf, Finsupp.update_apply, if_pos rfl], p2, p5⟩
    · rw [hcmp, if_neg (fun h ↦ he (compare_eq_iff_eq.1 h))]
      obtain ⟨i1, i2, i3⟩ := ih hl.tail
      exact ⟨by rw [i1, finFunOf, Finsupp.update_apply, if_neg (fun h ↦ he h.symm)], i2, i3⟩

theorem mem_aboveT {l : List (Term × Term)} (hl : PairsOK ι S l) {c : Term} (hc : c.NF ι)
    (hcS : AtomsIn S c) {p : Term × Term} :
    p ∈ aboveT ac c l ↔ p ∈ l ∧ c.eval ι < p.1.eval ι := by
  rw [aboveT, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨hp, h⟩
    obtain ⟨p1, -, -, p4, -⟩ := hl.2 p hp
    rw [cmpA_eq_of_agree hag hι p1 hc p4 hcS] at h
    exact ⟨hp, compare_gt_iff_gt.1 h⟩
  · rintro ⟨hp, h⟩
    obtain ⟨p1, -, -, p4, -⟩ := hl.2 p hp
    exact ⟨hp, by rw [cmpA_eq_of_agree hag hι p1 hc p4 hcS]; exact compare_gt_iff_gt.2 h⟩

theorem splitFin_spec {c : Term} (hc : c.NF ι) (hcS : AtomsIn S c) :
    c.eval ι = (splitFin ac c).1.eval ι + (splitFin ac c).2 ∧ ω ∣ (splitFin ac c).1.eval ι ∧
      (splitFin ac c).1.NF ι ∧ AtomsIn S (splitFin ac c).1 ∧
      ((splitFin ac c).1 = .zero ∨ (splitFin ac c).1.head = c.head) := by
  have hone : one.NF ι ∧ AtomsIn S one := ⟨one_spec.2, by simp [one]⟩
  by_cases hp : c.isPrincipal
  · have hsplit : splitFin ac c = if cmpA ac c one = .eq then (.zero, 1) else (c, 0) := by
      cases c <;> simp_all [splitFin, isPrincipal]
    have hcmp := cmpA_eq_of_agree hag hι hc hone.1 hcS hone.2
    rw [one_spec.1] at hcmp
    rw [hsplit, hcmp]
    by_cases h1 : c.eval ι = 1
    · rw [if_pos (compare_eq_iff_eq.2 h1)]
      simp [h1, NF]
    · rw [if_neg (fun h ↦ h1 (compare_eq_iff_eq.1 h))]
      exact ⟨by simp, omega0_dvd_of_isPrincipal (isPrincipal_eval hι hp)
        (eval_pos hι hc (ne_zero_of_isPrincipal hp)).ne' h1, hc, hcS, Or.inr rfl⟩
  rcases kind_cases c with rfl | ⟨p, r, rfl⟩ | ⟨a, b, rfl⟩ | hA
  · simp [splitFin, NF]
  · have hc' := hc
    simp only [NF] at hc'
    rw [atomsIn_add] at hcS
    obtain ⟨s1, s2, s3, s4, s5⟩ := splitFin_spec hc'.2.2.1 hcS.2
    have hcmp := cmpA_eq_of_agree hag hι hc'.2.1 hone.1 hcS.1 hone.2
    rw [one_spec.1] at hcmp
    have hpos : 0 < p.eval ι := eval_pos hι hc'.2.1 (ne_zero_of_isPrincipal hc'.1)
    simp only [splitFin]
    by_cases hz : (splitFin ac r).1 = .zero
    · rw [if_pos hz]
      rw [hz, eval_zero, zero_add] at s1
      by_cases h1 : p.eval ι = 1
      · rw [hcmp, if_pos (compare_eq_iff_eq.2 h1)]
        refine ⟨?_, dvd_zero _, by simp [NF], atomsIn_zero, Or.inl rfl⟩
        rw [eval_add, eval_zero, zero_add, h1, s1,
          show (splitFin ac r).2 + 1 = 1 + (splitFin ac r).2 by omega, Nat.cast_add, Nat.cast_one]
      · rw [hcmp, if_neg (fun h ↦ h1 (compare_eq_iff_eq.1 h))]
        refine ⟨by rw [eval_add, s1],
          omega0_dvd_of_isPrincipal (isPrincipal_eval hι hc'.1) hpos.ne' h1, hc'.2.1, hcS.1,
          Or.inr ?_⟩
        rw [head_of_not_add (not_add_of_isPrincipal hc'.1)]
        rfl
    · rw [if_neg hz]
      have hhv : (splitFin ac r).1.headVal ι ≤ p.eval ι := by
        rw [headVal_eq_eval_head, s5.resolve_left hz, ← headVal_eq_eval_head]
        exact hc'.2.2.2.2
      have hp1 : p.eval ι ≠ 1 := by
        intro h1
        have hω : IsPrincipal (· + ·) ω := by simpa using isPrincipal_add_omega0_opow 1
        have hlt : (splitFin ac r).1.eval ι < ω :=
          eval_lt_of_headVal_lt s3 hω (hhv.trans_lt (h1 ▸ one_lt_omega0))
        obtain ⟨k, hk⟩ := s2
        have hr0 : 0 < (splitFin ac r).1.eval ι := eval_pos hι s3 hz
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [hk, mul_zero] at hr0
          exact lt_irrefl _ hr0
        · rw [hk] at hlt
          exact absurd (Ordinal.le_mul_left ω (pos_iff_ne_zero.2 hk0)) (not_le.2 hlt)
      refine ⟨?_, ?_, ?_, by simp [hcS.1, s4], Or.inr rfl⟩
      · simp only [eval_add]
        rw [s1, add_assoc]
      · simp only [eval_add]
        exact (dvd_add_iff (omega0_dvd_of_isPrincipal (isPrincipal_eval hι hc'.1) hpos.ne' hp1)).2 s2
      · simp only [NF]
        exact ⟨hc'.1, hc'.2.1, s3, hz, hhv⟩
  · exact absurd (by simp [isPrincipal]) hp
  · exact absurd (isPrincipal_of_isAtom hA) hp
termination_by c.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem finDiff_spec {c c' : Term} (hc : c.NF ι) (hcS : AtomsIn S c) (hc' : c'.NF ι)
    (hc'S : AtomsIn S c') (hlt : c.eval ι < c'.eval ι) :
    (∀ n, finDiff ac c' c = some n → c'.eval ι - c.eval ι = n) ∧
      (finDiff ac c' c = none → ω ≤ c'.eval ι - c.eval ι) := by
  have hs := splitFin_spec hι hag hc hcS
  have ht := splitFin_spec hι hag hc' hc'S
  unfold finDiff
  generalize splitFin ac c = s at hs ⊢
  generalize splitFin ac c' = t at ht ⊢
  obtain ⟨R, k⟩ := s
  obtain ⟨R', k'⟩ := t
  simp only at hs ht ⊢
  obtain ⟨s1, s2, s3, s4, -⟩ := hs
  obtain ⟨t1, t2, t3, t4, -⟩ := ht
  rw [cmpA_eq_of_agree hag hι s3 t3 s4 t4]
  by_cases he : R.eval ι = R'.eval ι
  · rw [if_pos (compare_eq_iff_eq.2 he)]
    refine ⟨fun n hn ↦ ?_, fun h ↦ by simp at h⟩
    simp only [Option.some.injEq] at hn
    subst hn
    have hkk : k ≤ k' := by
      have h := hlt
      rw [s1, t1, he] at h
      exact_mod_cast ((add_lt_add_iff_left _).1 h).le
    apply sub_eq_of_add_eq
    rw [s1, t1, he, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hkk]
  · rw [if_neg (fun h ↦ he (compare_eq_iff_eq.1 h))]
    refine ⟨fun n hn ↦ by simp at hn, fun _ ↦ ?_⟩
    by_contra hlt'
    obtain ⟨n, hn⟩ := lt_omega0.1 (not_le.1 hlt')
    have hsum : c.eval ι + n = c'.eval ι := by
      rw [← hn]
      exact Ordinal.add_sub_cancel_of_le hlt.le
    rw [s1, t1, add_assoc, ← Nat.cast_add] at hsum
    exact he (eq_of_add_natCast_eq hsum s2 t2)

include hL hLS

theorem logAtom_iterate_spec (n : ℕ) {ζ : Term} (hζ : ζ.NF ι) (hζS : AtomsIn S ζ) :
    ((logAtom ac L)^[n] ζ).eval ι = (log (ι L))^[n] (ζ.eval ι) ∧
      ((logAtom ac L)^[n] ζ).NF ι ∧ AtomsIn S ((logAtom ac L)^[n] ζ) := by
  induction n with
  | zero => exact ⟨rfl, hζ, hζS⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨l1, l2, l3⟩ := logAtom_spec hι hag hL hLS i2 i3
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨by rw [l1, i1], l2, l3⟩

theorem thetaInvT_spec {c c' ζ : Term} (hc : c.NF ι) (hcS : AtomsIn S c) (hc' : c'.NF ι)
    (hc'S : AtomsIn S c') (hlt : c.eval ι < c'.eval ι) (hζ : ζ.NF ι) (hζS : AtomsIn S ζ) :
    (thetaInvT ac L (finDiff ac c' c) ζ).eval ι =
        thetaInv (ι L) (c'.eval ι - c.eval ι) (ζ.eval ι) ∧
      (thetaInvT ac L (finDiff ac c' c) ζ).NF ι ∧
      AtomsIn S (thetaInvT ac L (finDiff ac c' c) ζ) := by
  obtain ⟨d1, d2⟩ := finDiff_spec hι hag hc hcS hc' hc'S hlt
  cases hd : finDiff ac c' c with
  | none =>
    rw [thetaInv_of_omega0_le (d2 hd)]
    exact ⟨eval_zero ι, by simp [thetaInvT, NF], by simp [thetaInvT]⟩
  | some n =>
    rw [d1 n hd, thetaInv_natCast]
    exact logAtom_iterate_spec hι hag hL hLS n hζ hζS

theorem finLtAux_spec {l : List (Term × Term)} (hl : PairsOK ι S l) :
    ∀ (a : List (Term × Term)) (c fc ξ : Term), c.NF ι → AtomsIn S c → fc.NF ι →
      AtomsIn S fc → ξ.NF ι → AtomsIn S ξ → fc.eval ι = finFunOf ι l (c.eval ι) →
      KeysSorted ι a → (∀ p ∈ a, p ∈ l) →
      (∀ y, y ∈ above (finFunOf ι l) (c.eval ι) ↔ ∃ p ∈ a, p.1.eval ι = y) →
      (finLtAux ac L c fc a ξ = true ↔ FinLt (ι L) (finFunOf ι l) (c.eval ι) (ξ.eval ι)) := by
  intro a
  induction a with
  | nil =>
    intro c fc ξ hc hcS hfc hfcS hξ hξS hval _ _ habove
    have hne : ¬ (above (finFunOf ι l) (c.eval ι)).Nonempty := by
      rintro ⟨y, hy⟩
      obtain ⟨p, hp, -⟩ := (habove y).1 hy
      simp at hp
    rw [finLt_of_not_nonempty hne, ← hval, finLtAux, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
      cmpA_eq_of_agree hag hι hfc hξ hfcS hξS, compare_lt_iff_lt]
    constructor
    · rintro (rfl | h)
      · exact Or.inl (eval_zero ι)
      · exact Or.inr h
    · rintro (h | h)
      · left
        by_contra hne0
        exact (eval_pos hι hfc hne0).ne' h
      · exact Or.inr h
  | cons q rest ih =>
    intro c fc ξ hc hcS hfc hfcS hξ hξS hval ha hsub habove
    rw [KeysSorted, List.pairwise_cons] at ha
    obtain ⟨q1, q2, -, q4, q5⟩ := hl.2 q (hsub q (by simp))
    have hmem : q.1.eval ι ∈ above (finFunOf ι l) (c.eval ι) := (habove _).2 ⟨q, by simp, rfl⟩
    have hcq : c.eval ι < q.1.eval ι := (Finset.mem_filter.1 hmem).2
    have hne : (above (finFunOf ι l) (c.eval ι)).Nonempty := ⟨_, hmem⟩
    have hmin : (above (finFunOf ι l) (c.eval ι)).min' hne = q.1.eval ι := by
      refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun y hy ↦ ?_)
      obtain ⟨p, hp, rfl⟩ := (habove y).1 hy
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact le_rfl
      · exact (ha.1 p hp').le
    have habove' : ∀ y, y ∈ above (finFunOf ι l) (q.1.eval ι) ↔ ∃ p ∈ rest, p.1.eval ι = y := by
      intro y
      constructor
      · intro hy
        obtain ⟨hys, hqy⟩ := Finset.mem_filter.1 hy
        obtain ⟨p, hp, rfl⟩ := (habove _).1 (Finset.mem_filter.2 ⟨hys, hcq.trans hqy⟩)
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact absurd hqy (lt_irrefl _)
        · exact ⟨p, hp', rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have hy := (habove _).2 ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, ha.1 p hp⟩
    rw [finLt_of_nonempty hne, hmin, finLtAux, List.any_eq_true]
    obtain ⟨A, B⟩ := segsT_spec hι hag hL hLS hξ hξS
    have hstep : ∀ m ∈ segsT ac L ξ,
        ((cmpA ac fc m == .lt &&
            finLtAux ac L q.1 q.2 rest (thetaInvT ac L (finDiff ac q.1 c) (tlT ac L m))) = true ↔
          finFunOf ι l (c.eval ι) < m.eval ι ∧
            FinLt (ι L) (finFunOf ι l) (q.1.eval ι)
              (thetaInv (ι L) (q.1.eval ι - c.eval ι) (tl (ι L) (m.eval ι)))) := by
      intro m hm
      obtain ⟨m1, m2, -⟩ := A m hm
      obtain ⟨t1, t2, t3⟩ := tlT_spec hι hag hL hLS m1 m2
      obtain ⟨θ1, θ2, θ3⟩ := thetaInvT_spec hι hag hL hLS hc hcS q1 q4 hcq t2 t3
      rw [Bool.and_eq_true, beq_iff_eq, cmpA_eq_of_agree hag hι hfc m1 hfcS m2,
        compare_lt_iff_lt, hval,
        ih q.1 q.2 _ q1 q4 q2 q5 θ2 θ3 (finFunOf_apply_of_mem hl.1 (hsub q (by simp))).symm
          ha.2 (fun p hp ↦ hsub p (List.mem_cons_of_mem _ hp)) habove', θ1, t1]
    constructor
    · rintro ⟨m, hm, h⟩
      obtain ⟨h1, h2⟩ := (hstep m hm).1 h
      exact ⟨m.eval ι, (B _).2 ⟨m, hm, rfl⟩, h1, h2⟩
    · rintro ⟨μ, hμ, h1, h2⟩
      obtain ⟨m, hm, rfl⟩ := (B μ).1 hμ
      exact ⟨m, hm, (hstep m hm).2 ⟨h1, h2⟩⟩

/-- `finLtT` decides f <^c_Λ ξ of Definition 3.4.2 for the finite function of `l`. -/
theorem finLtT_spec {l : List (Term × Term)} (hl : PairsOK ι S l) {c ξ : Term} (hc : c.NF ι)
    (hcS : AtomsIn S c) (hξ : ξ.NF ι) (hξS : AtomsIn S ξ) :
    finLtT ac L l c ξ = true ↔ FinLt (ι L) (finFunOf ι l) (c.eval ι) (ξ.eval ι) := by
  obtain ⟨k1, k2, k3⟩ := lookupT_spec hι hag hl hc hcS
  refine finLtAux_spec hι hag hL hLS hl _ c _ ξ hc hcS k2 k3 hξ hξS k1
    (List.Pairwise.filter _ hl.1) (fun p hp ↦ ((mem_aboveT hι hag hl hc hcS).1 hp).1)
    (fun y ↦ ?_)
  rw [above, Finset.mem_filter, mem_support_finFunOf hι hl]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    exact ⟨p, (mem_aboveT hι hag hl hc hcS).2 ⟨hp, h⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hp', h⟩ := (mem_aboveT hι hag hl hc hcS).1 hp
    exact ⟨⟨p, hp', rfl⟩, h⟩

end Semantics

end Term

end PiNColl
