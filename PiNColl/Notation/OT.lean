import PiNColl.Notation.Order

/-!
# α ∈ OT(I_N) (Definitions 3.4.1, 3.24, 3.30, 3.31, 3.33), executable

`Term.inOT N α` decides α ∈ OT(I_N) with the order `Term.cmpOT N` of `Notation.Order`.
The recursion is on the length of α, with fuel.

Readings of the paper used here (see notes/00-paper-map-en.md):

* p0(α) is the argument of the last ψ in the ψ-subscript chain of α when its subscript is in
  SSt^M, and 0 otherwise. For a collapsed term this is b[ρ/S] (Definition 3.33.4).
* C_0(SC(a)) in (11) of Definition 3.31.5 is the closure of SC(a) ∪ {0, Ω, I_N} under + and
  φ, so (11) says SC(d) ∪ SC(ξ) ⊂ SC(a).
* In Definition 3.31.6 the ordinal d is existentially quantified. It suffices to try
  d ∈ {0} ∪ ((supp(f) ∪ supp(g)) ∩ c). g_d ≤ f_d is pointwise (Definition 3.4.1).
* For N ≥ 2 the set M_ρ contains terms T^{†⃗j} with T < S < T^{†⃗j} (for S = 0^{†1} and
  ρ = ψ_S(0), the term 0^{†2} ∈ C_0(ρ)), and Definition 3.33 gives them no collapse: clause 2
  covers S^{†⃗i} with ⃗i ≤ i + 1 only. Here T^{†⃗j}[ρ/S] is a term of OT(I_N) for such
  T^{†⃗j} ∈ M_ρ, and it is the collapse of T^{†⃗j}.
* A collapsed term x (one with `marker x ≠ none`, other than S^{†⃗i}[ρ/S]) is in OT(I_N) iff
  its outermost decomposition x = x0[ρ/T] has x0 ∈ OT(I_N), T ≤ x0 ∈ M_ρ and the collapse
  x0[ρ/T] of Definition 3.33 gives x back (Definition 3.31.9).
-/

namespace PiNColl

namespace Term

section Helpers

variable (ac : Term → Term → Ordering)

/-- The summands of the Cantor normal form. -/
def summands : Term → List Term
  | .zero => []
  | .add p r => p :: summands r
  | p => [p]

/-- The sum of a list of summands. -/
def ofSummands : List Term → Term
  | [] => .zero
  | [p] => p
  | p :: ps => .add p (ofSummands ps)

/-- Every coefficient of the base-L normal form except the last is 1 (Definition 3.4.1),
on the list of Cantor summands. -/
def isFinValL (L : Term) : List Term → Bool
  | [] => true
  | p :: ps =>
    -- the block of summands with the same log_L as p, and the rest
    let e := logAtom ac L p
    let rest := ps.dropWhile (fun q ↦ cmpA ac (logAtom ac L q) e == .eq)
    rest.isEmpty || ((ps.length == rest.length) && cmpA ac p (powAtom ac L e) == .eq &&
      isFinValL L rest)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := (List.dropWhile_sublist (l := ps) (fun q ↦ cmpA ac (logAtom ac L q) (logAtom ac L p) ==
    .eq)).length_le
  omega

/-- x · ω for x in normal form. -/
def mulOmega (x : Term) : Term :=
  match x with
  | .zero => .zero
  | x => opowT ac (addT ac (logT x.head) one)

/-- Irreducibility of a finite function given by its increasing list of pairs
(Definition 3.24), with fuel. -/
def irredF (L : Term) : ℕ → List (Term × Term) → Bool
  | 0, _ => true
  | n + 1, l =>
    match l.reverse with
    | (cd, fcd) :: (c, fc) :: rest =>
      let t := thetaTT ac L (subT ac cd c) fcd
      cmpA ac t (tlT ac L fc) == .lt && irredF L n ((c, addT ac fc t) :: rest).reverse
    | _ => true

/-- Irreducibility (Definition 3.24). -/
def irred (L : Term) (l : List (Term × Term)) : Bool := irredF ac L l.length l

/-- The keys increase and the values are not 0. -/
def pairsSorted (l : List (Term × Term)) : Bool :=
  l.all (fun p ↦ p.2 != .zero) &&
    (l.zip l.tail).all (fun pq ↦ cmpA ac pq.1.1 pq.2.1 == .lt)

/-- The ψ-condition of the normal form φβγ: β, γ < φβγ. -/
def phiOK (β γ : Term) : Bool :=
  !(γ == .zero && β.isAtom) &&
    (!γ.isAtom || cmpA ac β γ != .lt) &&
    (match γ with
      | .phi δ _ => cmpA ac β δ != .lt
      | _ => true)

/-- x is a †-term. -/
def isDag : Term → Bool
  | .dag _ _ => true
  | _ => false

/-- x = S^{†⃗i} for the returned ⃗i. -/
def dagsOver (S : Term) : Term → Option (List ℕ)
  | x@(.dag j y) => if x == S then some [] else (dagsOver S y).map (· ++ [j])
  | x => if x == S then some [] else none

end Helpers

/-! ### p0, M_α and the collapse -/

/-- p0(α) (Definition 3.30.2). -/
def p0 : Term → Term
  | .psi σ _ a =>
    match σ with
    | .psi _ _ _ => p0 σ
    | .dag _ _ => a
    | .coll _ _ _ => a
    | _ => .zero
  | _ => .zero

mutual

/-- The collapse x ↦ x[ρ/S] (Definition 3.33), with `lt` the order. -/
def collT (lt : Term → Term → Bool) (ρ S : Term) : Term → Term
  | .zero => .zero
  | .Omega => .Omega
  | .IN => .ibr ρ
  | x@(.add a b) => if lt x S then x else .add (collT lt ρ S a) (collT lt ρ S b)
  | x@(.phi a b) => if lt x S then x else .phi (collT lt ρ S a) (collT lt ρ S b)
  | x@(.psi σ f a) =>
      if lt x S then x else .psi (collT lt ρ S σ) (collTF lt ρ S f) (collT lt ρ S a)
  | x@(.dag j y) =>
      if lt x S then x
      else if x == S then ρ
      else if (dagsOver S x).isSome || lt (dagBase x) S then .coll x ρ S
      else .dag j (collT lt ρ S y)
  | x@(.ibr τ) => if lt x S then x else .ibr (collT lt ρ S τ)
  | x@(.coll a τ T) =>
      if lt x S then x
      else if x == S then ρ
      else
        match dagsOver T a with
        | some js => .coll (dags (collT lt ρ S T) js) (collT lt ρ S τ) (collT lt ρ S T)
        | none => x

/-- The collapse of a finite function. -/
def collTF (lt : Term → Term → Bool) (ρ S : Term) : FTerm → FTerm
  | .nil => .nil
  | .cons c ξ f => .cons (collT lt ρ S c) (collT lt ρ S ξ) (collTF lt ρ S f)

end

section OT

variable (N : ℕ)

/-- x < y in OT(I_N). -/
def ltOT (x y : Term) : Bool := cmpOT N x y == .lt

/-- x ≤ y in OT(I_N). -/
def leOT (x y : Term) : Bool := cmpOT N x y != .gt

/-- x ∈ M_ρ = C_{p0(ρ)}(ρ): K_ρ(x) < p0(ρ) (Definition 3.30.1). -/
def inM (ρ x : Term) : Bool := kLt (atomCmp N) ρ [x] (p0 ρ)

/-- The conditions of Definition 3.31.5 on α = ψ_S^f(a), given that S and a are in OT. -/
def rule5 (S : Term) (f : FTerm) (a : Term) (inOT : Term → Bool) : Bool :=
  let ac := atomCmp N
  let fl := f.toList
  (match fl with
    | [] => true
    | [(d, ξ)] =>
      inOT d && inOT ξ && ltOT N .zero ξ &&
        ltOT N ξ (powAtom ac .IN (.add one one)) && ltOT N d .IN &&
        isFinValL ac .IN (summands ξ) &&
        (SC d ++ SC ξ).all (fun A ↦ (SC a).contains A)
    | _ => false) &&
  kLt ac S (S :: a :: f.fld) a &&
  (match dagBase S with
    | .psi .IN .nil b => ltOT N b a
    | _ => true)

/-- The conditions of Definition 3.31.6 on α = ψ_π^g(a), given that π and a are in OT. -/
def rule6 (α π : Term) (g : FTerm) (a : Term) (inOT : Term → Bool) : Bool :=
  let ac := atomCmp N
  let fl := (m π).toList
  let gl := g.toList
  (match chainEnd π with
    | .dag _ _ => true
    | _ => false) &&
  gl.all (fun p ↦ inOT p.1 && inOT p.2) &&
  (if gl.isEmpty then fl.any (fun p ↦ p.1 != .zero)
   else
    pairsSorted ac gl && irred ac .IN gl &&
      gl.all (fun p ↦ ltOT N p.1 .IN && isFinValL ac .IN (summands p.2)) &&
      fl.any fun cp ↦
        let c := cp.1
        ((Term.zero :: (fl.map (·.1) ++ gl.map (·.1))).filter (fun d ↦ ltOT N d c)).any fun d ↦
          (fl.map (·.1) ++ gl.map (·.1)).all (fun e ↦ !(ltOT N d e && ltOT N e c)) &&
          gl.all (fun p ↦ !(ltOT N p.1 d) || leOT N p.2 (lookupT ac p.1 fl)) &&
          ltOT N (lookupT ac d gl)
            (addT ac (lookupT ac d fl) (mulOmega ac (thetaTT ac .IN (subT ac c d) cp.2))) &&
          finLtT ac .IN gl c cp.2) &&
  kLt ac π (π :: a :: g.fld) a &&
  (g.fld ++ [p0 α]).all (fun y ↦ kLt ac α [y] (p0 α))

/-- α ∈ OT(I_N) (Definition 3.31), with fuel. -/
def inOTF : ℕ → Term → Bool
  | 0, _ => false
  | n + 1, x =>
    let ac := atomCmp N
    match x with
    | .zero => true
    | .Omega => true
    | .IN => true
    | .add a b =>
      a.isPrincipal && b != .zero && cmpA ac b.head a != .gt && inOTF n a && inOTF n b
    | .phi b c =>
      inOTF n b && inOTF n c && phiOK ac b c && (b == .zero || (ltOT N b .IN && ltOT N c .IN))
    | .coll a ρ S =>
      inOTF n S && inOTF n ρ && ρ.isPsi && prec ρ S &&
        (match S with
          | .dag _ _ => true
          | .coll _ _ _ => true
          | _ => false) &&
        (match sstLevel S, dagsOver S a with
          | some i, some is => decide (DagSeqLe is i)
          | _, none =>
            a.isDag && inOTF n a && ltOT N (dagBase a) S && ltOT N S a && inM N ρ a
          | _, _ => false)
    | x =>
      if (marker x).isSome then
        match decomp x with
        | some (T, ρ, x0, false) =>
          inOTF n x0 && inOTF n ρ && prec ρ T &&
            (match T with
              | .dag _ _ => true
              | .coll _ _ _ => true
              | _ => false) &&
            leOT N T x0 && inM N ρ x0 && collT (ltOT N) ρ T x0 == x
        | _ => false
      else
        match x with
        | .dag j y =>
          0 < j &&
            (y == .zero && j ≤ N ||
              inOTF n y &&
                (match y.isPsi, lstLevel N y, sstLevel y with
                  | true, some i, _ => j ≤ i
                  | false, _, some i => j ≤ i
                  | _, _, _ => false))
        | .psi .Omega .nil a => inOTF n a && kLt ac x [a] a
        | .psi .IN .nil a => inOTF n a && kLt ac x [a] a
        | .psi σ f a =>
          inOTF n σ && inOTF n a &&
            (match σ with
              | .dag _ _ => rule5 N σ f a (inOTF n)
              | .psi _ _ _ => rule6 N x σ f a (inOTF n)
              | _ => false)
        | _ => false

/-- α ∈ OT(I_N) (Definition 3.31). -/
def inOT (x : Term) : Bool := inOTF N (2 * x.size + 2) x

end OT

end Term

end PiNColl
