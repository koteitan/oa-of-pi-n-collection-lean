import PiNColl.Notation.Order

/-!
# f <^0_lx g for finite functions with one pair

The finite functions of Definition 3.31.5 have at most one pair: f = {(d, ξ)} with d < I_N and
0 < ξ < I_N^2. On them f <^0_lx g (Definition 3.25) with base I_N is the lexicographic order of
(d, ξ), and the empty function is the least.

The reason: for d < d' the definition asks tl(ν) ≤ θ̃_{d'-d}(ξ'; I_N) for a segment ν of ξ, and
θ̃_e(ξ'; Λ) ≥ Λ ≥ tl(ν) for e ≠ 0, ξ' ≠ 0 and ν < Λ^2.
-/

namespace PiNColl

open Ordinal

universe u

section OrdinalFacts

variable {Λ : Ordinal.{u}}

/-- θ̃_b(ξ; Λ) ≥ ξ. -/
theorem self_le_thetaT (hΛ : 1 ≤ Λ) (b ξ : Ordinal.{u}) : ξ ≤ thetaT Λ b ξ := by
  induction b using WellFoundedLT.induction with
  | _ b ih =>
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [thetaT_of_ne_zero hb, phiT]
  have h1 := ih _ (sub_opow_log_lt hb)
  exact h1.trans ((le_mul_right _ (zero_lt_one.trans_le hΛ)).trans (right_le_veblen _ _))

/-- θ̃_b(ξ; Λ) ≥ Λ for b ≠ 0 and ξ ≠ 0. -/
theorem le_thetaT (hΛ : 1 ≤ Λ) {b ξ : Ordinal.{u}} (hb : b ≠ 0) (hξ : ξ ≠ 0) :
    Λ ≤ thetaT Λ b ξ := by
  rw [thetaT_of_ne_zero hb, phiT]
  have h1 : ξ ≤ thetaT Λ (b - ω ^ log ω b) ξ := self_le_thetaT hΛ _ _
  have h2 : 0 < thetaT Λ (b - ω ^ log ω b) ξ := lt_of_lt_of_le (pos_iff_ne_zero.2 hξ) h1
  exact (le_mul_left _ h2).trans (right_le_veblen _ _)

/-- tl(μ) ≤ Λ for μ < Λ^2. -/
theorem tl_le_of_lt_sq (hΛ : 1 < Λ) {μ : Ordinal.{u}} (hμ : μ < Λ ^ (2 : Ordinal.{u})) :
    tl Λ μ ≤ Λ := by
  refine (tl_le_hd hΛ μ).trans ?_
  rw [hd]
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp only [log_zero_right, opow_zero]
    exact hΛ.le
  have hlog : log Λ μ < 2 := (lt_opow_iff_log_lt hΛ hμ0).1 hμ
  have hlog1 : log Λ μ ≤ 1 := by
    have : (2 : Ordinal.{u}) = Order.succ 1 := by
      rw [Order.succ_eq_add_one, one_add_one_eq_two]
    rw [this] at hlog
    exact Order.lt_succ_iff.1 hlog
  calc Λ ^ log Λ μ ≤ Λ ^ (1 : Ordinal.{u}) := opow_le_opow_right (zero_lt_one.trans hΛ) hlog1
    _ = Λ := opow_one Λ

end OrdinalFacts

namespace Term

section SubT

variable {ac : Term → Term → Ordering}

theorem subT_zero_right (e : Term) : subT ac e .zero = e := by
  cases e <;> rfl

theorem subT_add_add (p r q s : Term) :
    subT ac (.add p r) (.add q s) = if cmpA ac p q = .eq then subT ac r s else .add p r := rfl

theorem subT_add_nonadd {p r c : Term} (hc : c ≠ .zero) (hc' : ∀ q s, c ≠ .add q s) :
    subT ac (.add p r) c = if cmpA ac p c = .eq then r else .add p r := by
  cases c <;> simp_all [subT]

theorem subT_nonadd_add {e q s : Term} (he : e ≠ .zero) (he' : ∀ p r, e ≠ .add p r) :
    subT ac e (.add q s) = if cmpA ac e q = .eq then .zero else e := by
  cases e <;> simp_all [subT]

theorem subT_nonadd_nonadd {e c : Term} (he : e ≠ .zero) (he' : ∀ p r, e ≠ .add p r)
    (hc : c ≠ .zero) (hc' : ∀ q s, c ≠ .add q s) :
    subT ac e c = if cmpA ac e c = .eq then .zero else e := by
  cases e <;> cases c <;> simp_all [subT]

variable {ι : Term → Ordinal.{u}} (hι : ∀ A : Term, A.isAtom → IsStronglyCritical (ι A))
  {S : Set Term} (hag : Agree ac ι S)

include hι hag in
theorem subT_spec_aux (n : ℕ) : ∀ (e c : Term), e.size ≤ n → e.NF ι → c.NF ι →
    AtomsIn S e → AtomsIn S c → c.eval ι < e.eval ι →
    (subT ac e c).NF ι ∧ AtomsIn S (subT ac e c) ∧ (subT ac e c).eval ι ≠ 0 := by
  induction n with
  | zero => intro e _ hn; have := e.size_pos; omega
  | succ n ih =>
  intro e c hn he hc heS hcS h
  have hne : e.eval ι ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  have he0 : e ≠ .zero := by rintro rfl; simp at hne
  by_cases hc0 : c = .zero
  · subst hc0
    rw [subT_zero_right]
    exact ⟨he, heS, hne⟩
  by_cases heA : ∃ p r, e = .add p r
  · obtain ⟨p, r, rfl⟩ := heA
    have he' := he
    simp only [NF] at he'
    obtain ⟨-, hpN, hrN, -, -⟩ := he'
    rw [atomsIn_add] at heS
    by_cases hcA : ∃ q s, c = .add q s
    · obtain ⟨q, s, rfl⟩ := hcA
      rw [subT_add_add]
      have hc' := hc
      simp only [NF] at hc'
      obtain ⟨-, hqN, hsN, -, -⟩ := hc'
      rw [atomsIn_add] at hcS
      split_ifs with hpq
      · rw [cmpA_eq_of_agree hag hι hpN hqN heS.1 hcS.1, compare_eq_iff_eq] at hpq
        simp only [eval_add, hpq] at h
        exact ih r s (by simp only [Term.size] at hn; omega) hrN hsN heS.2 hcS.2
          ((add_lt_add_iff_left _).1 h)
      · exact ⟨he, atomsIn_add.2 heS, hne⟩
    · push Not at hcA
      rw [subT_add_nonadd hc0 hcA]
      split_ifs with hpq
      · rw [cmpA_eq_of_agree hag hι hpN hc heS.1 hcS, compare_eq_iff_eq] at hpq
        refine ⟨hrN, heS.2, fun h0 ↦ ?_⟩
        simp only [eval_add, h0, add_zero, hpq] at h
        exact lt_irrefl _ h
      · exact ⟨he, atomsIn_add.2 heS, hne⟩
  · push Not at heA
    by_cases hcA : ∃ q s, c = .add q s
    · obtain ⟨q, s, rfl⟩ := hcA
      rw [subT_nonadd_add he0 heA]
      split_ifs with hpq
      · have hc' := hc
        simp only [NF] at hc'
        rw [atomsIn_add] at hcS
        rw [cmpA_eq_of_agree hag hι he hc'.2.1 heS hcS.1, compare_eq_iff_eq] at hpq
        simp only [eval_add, ← hpq] at h
        exact absurd h (not_lt.2 le_self_add)
      · exact ⟨he, heS, hne⟩
    · push Not at hcA
      rw [subT_nonadd_nonadd he0 heA hc0 hcA]
      split_ifs with hpq
      · rw [cmpA_eq_of_agree hag hι he hc heS hcS, compare_eq_iff_eq] at hpq
        rw [hpq] at h
        exact absurd h (lt_irrefl _)
      · exact ⟨he, heS, hne⟩

include hι hag in
/-- e - c for c < e is in normal form, has its atoms among those of e, and is not 0. -/
theorem subT_spec {e c : Term} (he : e.NF ι) (hc : c.NF ι) (heS : AtomsIn S e)
    (hcS : AtomsIn S c) (h : c.eval ι < e.eval ι) :
    (subT ac e c).NF ι ∧ AtomsIn S (subT ac e c) ∧ (subT ac e c).eval ι ≠ 0 :=
  subT_spec_aux hι hag _ e c le_rfl he hc heS hcS h

end SubT

/-! ### f <^0_lx g on functions with at most one pair -/

section Lx

variable {ac : Term → Term → Ordering}

theorem cmpA_zero_bne_gt (x : Term) : (cmpA ac .zero x != .gt) = true := by
  by_cases h : x = .zero
  · subst h; simp
  · rw [cmpA_zero_left h]; rfl

theorem lookupT_single (c d ξ : Term) :
    lookupT ac c [(d, ξ)] = if cmpA ac d c = .eq then ξ else .zero := by
  simp [lookupT]

variable {ι : Term → Ordinal.{u}} (hι : ∀ A : Term, A.isAtom → IsStronglyCritical (ι A))
  {S : Set Term} (hag : Agree ac ι S) {L : Term} (hL : L.isAtom) (hLS : L ∈ S)

/-- The facts on a pair (d, ξ) of a finite function of Definition 3.31.5 that the lemma uses:
ξ ≠ 0 and ξ < Λ^2 for the base Λ. -/
structure PairOK (ι : Term → Ordinal.{u}) (S : Set Term) (L d ξ : Term) : Prop where
  dN : d.NF ι
  xN : ξ.NF ι
  dS : AtomsIn S d
  xS : AtomsIn S ξ
  x0 : ξ.eval ι ≠ 0
  xL : ξ.eval ι < ι L ^ (2 : Ordinal.{u})

include hι hag hL hLS

/-- A segment of ξ above x is found when x < ξ. -/
theorem find_segsT {x ξ : Term} (hxN : x.NF ι) (hxS : AtomsIn S x) (hξN : ξ.NF ι)
    (hξS : AtomsIn S ξ) (h : x.eval ι < ξ.eval ι) :
    ∃ μ, (segsT ac L ξ).find? (fun μ ↦ cmpA ac x μ == .lt) = some μ ∧
      μ ∈ segsT ac L ξ := by
  obtain ⟨h1, h2⟩ := segsT_spec hι hag hL hLS hξN hξS
  obtain ⟨m, hm, hme⟩ := (h2 (ξ.eval ι)).1 (isSegment_self (hι L hL).one_lt _)
  cases hf : (segsT ac L ξ).find? (fun μ ↦ cmpA ac x μ == .lt) with
  | none =>
    rw [List.find?_eq_none] at hf
    have := hf m hm
    obtain ⟨hmN, hmS, -⟩ := h1 m hm
    rw [cmpA_eq_of_agree hag hι hxN hmN hxS hmS, hme, compare_lt_iff_lt.2 h] at this
    exact absurd rfl this
  | some μ => exact ⟨μ, rfl, List.mem_of_find?_eq_some hf⟩

/-- tl(μ) ≤ θ̃_e(ζ; Λ) for a segment μ of ξ < Λ^2, e ≠ 0 and ζ ≠ 0. -/
theorem tl_le_thetaTT {μ ξ e ζ : Term} (hξN : ξ.NF ι) (hξS : AtomsIn S ξ)
    (hξL : ξ.eval ι < ι L ^ (2 : Ordinal.{u})) (hμ : μ ∈ segsT ac L ξ) (heN : e.NF ι)
    (heS : AtomsIn S e) (he0 : e.eval ι ≠ 0) (hζN : ζ.NF ι) (hζS : AtomsIn S ζ)
    (hζ0 : ζ.eval ι ≠ 0) :
    (cmpA ac (tlT ac L μ) (thetaTT ac L e ζ) != .gt) = true := by
  obtain ⟨h1, h2⟩ := segsT_spec hι hag hL hLS hξN hξS
  obtain ⟨hμN, hμS, -⟩ := h1 μ hμ
  have hseg : IsSegment (ι L) (μ.eval ι) (ξ.eval ι) := (h2 _).2 ⟨μ, hμ, rfl⟩
  obtain ⟨t1, t2, t3⟩ := tlT_spec hι hag hL hLS hμN hμS
  obtain ⟨s1, s2, s3⟩ := thetaTT_spec hι hag hL hLS heN hζN heS hζS
  have hΛ := (hι L hL).one_lt
  have ha : tl (ι L) (μ.eval ι) ≤ ι L := tl_le_of_lt_sq hΛ (lt_of_le_of_lt hseg.le hξL)
  have hb : ι L ≤ thetaT (ι L) (e.eval ι) (ζ.eval ι) := le_thetaT hΛ.le he0 hζ0
  rw [cmpA_eq_of_agree hag hι t2 s2 t3 s3, t1, s1]
  have : ¬ compare (tl (ι L) (μ.eval ι)) (thetaT (ι L) (e.eval ι) (ζ.eval ι)) = .gt := by
    rw [compare_gt_iff_gt, not_lt]; exact ha.trans hb
  simpa using this

/-- On functions with one pair, f <^0_lx g is the lexicographic order of (d, ξ). -/
theorem lxLt_single {d ξ d' ξ' : Term} (p : PairOK ι S L d ξ) (q : PairOK ι S L d' ξ') :
    lxLt ac L [(d, ξ)] [(d', ξ')] = true ↔
      d.eval ι < d'.eval ι ∨ (d.eval ι = d'.eval ι ∧ ξ.eval ι < ξ'.eval ι) := by
  have hξ0 : ξ ≠ .zero := by rintro rfl; exact p.x0 (by simp)
  have hξ'0 : ξ' ≠ .zero := by rintro rfl; exact q.x0 (by simp)
  have e1 : cmpA ac ξ .zero = .gt := cmpA_zero_right hξ0
  have e2 : cmpA ac .zero ξ' = .lt := cmpA_zero_left hξ'0
  have e3 : cmpA ac .zero ξ = .lt := cmpA_zero_left hξ0
  have e4 : cmpA ac ξ' .zero = .gt := cmpA_zero_right hξ'0
  have edd : cmpA ac d d = .eq := by
    rw [cmpA_eq_of_agree hag hι p.dN p.dN p.dS p.dS]; exact compare_eq_iff_eq.2 rfl
  have ed'd' : cmpA ac d' d' = .eq := by
    rw [cmpA_eq_of_agree hag hι q.dN q.dN q.dS q.dS]; exact compare_eq_iff_eq.2 rfl
  have z0 : (Term.zero).NF ι := trivial
  have zp : ∀ {x : Term}, x.eval ι ≠ 0 → (Term.zero).eval ι < x.eval ι := fun h ↦ by
    rw [eval_zero]; exact pos_iff_ne_zero.2 h
  obtain ⟨ν, hν1, hν2⟩ := find_segsT hι hag hL hLS z0 atomsIn_zero p.xN p.xS (zp p.x0)
  obtain ⟨μ, hμ1, hμ2⟩ := find_segsT hι hag hL hLS z0 atomsIn_zero q.xN q.xS (zp q.x0)
  rcases lt_trichotomy (d.eval ι) (d'.eval ι) with hlt | heq | hgt
  · have h1 : cmpA ac d d' = .lt := by
      rw [cmpA_eq_of_agree hag hι p.dN q.dN p.dS q.dS]; exact compare_lt_iff_lt.2 hlt
    have h2 : cmpA ac d' d = .gt := by
      rw [cmpA_eq_of_agree hag hι q.dN p.dN q.dS p.dS]; exact compare_gt_iff_gt.2 hlt
    obtain ⟨s1, s2, s3⟩ := subT_spec hι hag q.dN p.dN q.dS p.dS hlt
    have ht := tl_le_thetaTT hι hag hL hLS p.xN p.xS p.xL hν2 s1 s2 s3 q.xN q.xS q.x0
    simp [lxLt, lxF, diffKey, lookupT_single, h1, h2, edd, ed'd', e1, e2,
      cmpA_zero_bne_gt, hν1, hμ1, ht, hlt]
  · have h1 : cmpA ac d d' = .eq := by
      rw [cmpA_eq_of_agree hag hι p.dN q.dN p.dS q.dS]; exact compare_eq_iff_eq.2 heq
    have h2 : cmpA ac d' d = .eq := by
      rw [cmpA_eq_of_agree hag hι q.dN p.dN q.dS p.dS]; exact compare_eq_iff_eq.2 heq.symm
    rcases lt_trichotomy (ξ.eval ι) (ξ'.eval ι) with hx | hx | hx
    · have k1 : cmpA ac ξ ξ' = .lt := by
        rw [cmpA_eq_of_agree hag hι p.xN q.xN p.xS q.xS]; exact compare_lt_iff_lt.2 hx
      obtain ⟨μ', hμ'1, -⟩ := find_segsT hι hag hL hLS p.xN p.xS q.xN q.xS hx
      simp [lxLt, lxF, diffKey, lookupT_single, h1, h2, edd, ed'd', k1, cmpA_zero_bne_gt,
        hμ'1, heq, hx]
    · have k1 : cmpA ac ξ ξ' = .eq := by
        rw [cmpA_eq_of_agree hag hι p.xN q.xN p.xS q.xS]; exact compare_eq_iff_eq.2 hx
      simp [lxLt, lxF, diffKey, lookupT_single, h1, h2, edd, ed'd', k1, cmpA_zero_bne_gt,
        heq, hx]
    · have k1 : cmpA ac ξ ξ' = .gt := by
        rw [cmpA_eq_of_agree hag hι p.xN q.xN p.xS q.xS]; exact compare_gt_iff_gt.2 hx
      have k2 : cmpA ac ξ' ξ = .lt := by
        rw [cmpA_eq_of_agree hag hι q.xN p.xN q.xS p.xS]; exact compare_lt_iff_lt.2 hx
      obtain ⟨ν', hν'1, -⟩ := find_segsT hι hag hL hLS q.xN q.xS p.xN p.xS hx
      simp [lxLt, lxF, diffKey, lookupT_single, h1, h2, edd, ed'd', k1, cmpA_zero_bne_gt,
        hν'1, heq, not_lt.2 hx.le]
  · have h1 : cmpA ac d d' = .gt := by
      rw [cmpA_eq_of_agree hag hι p.dN q.dN p.dS q.dS]; exact compare_gt_iff_gt.2 hgt
    have h2 : cmpA ac d' d = .lt := by
      rw [cmpA_eq_of_agree hag hι q.dN p.dN q.dS p.dS]; exact compare_lt_iff_lt.2 hgt
    obtain ⟨s1, s2, s3⟩ := subT_spec hι hag p.dN q.dN p.dS q.dS hgt
    have ht := tl_le_thetaTT hι hag hL hLS q.xN q.xS q.xL hμ2 s1 s2 s3 p.xN p.xS p.x0
    have ht' : cmpA ac (tlT ac L μ) (thetaTT ac L (subT ac d d') ξ) ≠ .gt := by
      simpa using ht
    simp [lxLt, lxF, diffKey, lookupT_single, h1, h2, edd, ed'd', e1, e2,
      cmpA_zero_bne_gt, hν1, hμ1, ht', not_lt.2 hgt.le, hgt.ne']

/-- The empty function is below every function with one pair. -/
theorem lxLt_nil_single {d' ξ' : Term} (q : PairOK ι S L d' ξ') :
    lxLt ac L [] [(d', ξ')] = true := by
  have hξ'0 : ξ' ≠ .zero := by rintro rfl; exact q.x0 (by simp)
  have e2 : cmpA ac .zero ξ' = .lt := cmpA_zero_left hξ'0
  have ed'd' : cmpA ac d' d' = .eq := by
    rw [cmpA_eq_of_agree hag hι q.dN q.dN q.dS q.dS]; exact compare_eq_iff_eq.2 rfl
  have zp : (Term.zero).eval ι < ξ'.eval ι := by
    rw [eval_zero]; exact pos_iff_ne_zero.2 q.x0
  obtain ⟨μ, hμ1, -⟩ := find_segsT hι hag hL hLS (x := .zero) trivial atomsIn_zero q.xN q.xS zp
  simp [lxLt, lxF, diffKey, lookupT, ed'd', e2, cmpA_zero_bne_gt, hμ1]

/-- No function is below the empty function. -/
theorem lxLt_single_nil {d ξ : Term} (p : PairOK ι S L d ξ) :
    lxLt ac L [(d, ξ)] [] = false := by
  have hξ0 : ξ ≠ .zero := by rintro rfl; exact p.x0 (by simp)
  have e1 : cmpA ac ξ .zero = .gt := cmpA_zero_right hξ0
  have edd : cmpA ac d d = .eq := by
    rw [cmpA_eq_of_agree hag hι p.dN p.dN p.dS p.dS]; exact compare_eq_iff_eq.2 rfl
  have zp : (Term.zero).eval ι < ξ.eval ι := by
    rw [eval_zero]; exact pos_iff_ne_zero.2 p.x0
  obtain ⟨ν, hν1, -⟩ := find_segsT hι hag hL hLS (x := .zero) trivial atomsIn_zero p.xN p.xS zp
  simp [lxLt, lxF, diffKey, lookupT, edd, e1, cmpA_zero_bne_gt, hν1]

omit hι hag hL hLS in
theorem lxLt_nil_nil : lxLt ac L [] [] = false := by
  simp [lxLt, lxF, diffKey]

end Lx

end Term

end PiNColl
