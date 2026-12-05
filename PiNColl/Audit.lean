import PiNColl

/-!
# Axiom audit

Every theorem listed here must depend only on `propext`, `Classical.choice` and `Quot.sound`.
Check with `leanman check PiNColl/Audit.lean`.
-/

-- Definition 3.1
#print axioms PiNColl.theta_add_opow
#print axioms PiNColl.thetaT_add_opow
#print axioms PiNColl.thetaT_natCast
-- Definition 3.2, Proposition 3.5
#print axioms PiNColl.exists_segment_ge
#print axioms PiNColl.thetaInv_of_one_lt
#print axioms PiNColl.thetaInv_of_one_lt_of_log_eq_zero
#print axioms PiNColl.thetaInv_mono
#print axioms PiNColl.thetaT_thetaInv_le
#print axioms PiNColl.thetaT_thetaInv_counterexample
-- Definition 3.4, Proposition 3.6
#print axioms PiNColl.FinLt.mono
#print axioms PiNColl.FinIrred
#print axioms PiNColl.LxLt
-- Notation/Arith: comparison of normal forms
#print axioms PiNColl.Term.cmpA_eq_compare
#print axioms PiNColl.Term.NFc_iff_NF
#print axioms PiNColl.Term.exists_interp
#print axioms PiNColl.Term.cmpA_swap
#print axioms PiNColl.Term.cmpA_eq_iff
#print axioms PiNColl.Term.cmpA_trans
-- Notation/Syntax
#print axioms PiNColl.Term.prec_iff_transGen
#print axioms PiNColl.Term.wellFounded_prec
#print axioms PiNColl.Term.eq_chainEnd_of_prec
#print axioms PiNColl.Term.dags_dagBase_dagSeq
-- Notation/Ops
#print axioms PiNColl.Term.addT_spec
#print axioms PiNColl.Term.phiNT_spec
#print axioms PiNColl.Term.powAtom_spec
#print axioms PiNColl.Term.thetaTT_spec
-- Theta/Segment, Notation/BaseOps
#print axioms PiNColl.log_eq_log_omega0_div
#print axioms PiNColl.isSegment_add_iff
#print axioms PiNColl.Term.logAtom_spec
#print axioms PiNColl.Term.hdT_spec
#print axioms PiNColl.Term.tlT_spec
#print axioms PiNColl.Term.segsT_spec
#print axioms PiNColl.Term.splitFin_spec
#print axioms PiNColl.Term.finDiff_spec
#print axioms PiNColl.Term.thetaInvT_spec
#print axioms PiNColl.Term.finLtT_spec
-- Notation/Congr, Notation/OrderUnfold
#print axioms PiNColl.Term.cmpA_congr
#print axioms PiNColl.Term.segsT_congr
#print axioms PiNColl.Term.lxLt_congr
#print axioms PiNColl.Term.ltCases_congr
#print axioms PiNColl.Term.ltAtom_eq
-- Notation/Linear, Notation/LinearDag
#print axioms PiNColl.Term.ltAtom_irrefl
#print axioms PiNColl.Term.ltAtom_psi_sub
#print axioms PiNColl.Term.isLinOn_Frag
#print axioms PiNColl.Term.ltAtom_tri_Frag
#print axioms PiNColl.Term.ltAtom_trans_Frag
#print axioms PiNColl.Term.cmpOT_swap_Frag
#print axioms PiNColl.Term.cmpOT_eq_iff_Frag
#print axioms PiNColl.Term.cmpOT_trans_Frag
#print axioms PiNColl.Term.ltAtom_L2
#print axioms PiNColl.Term.isLinOn_inOT_frag
-- Notation/PsiS: the fragment with ψ_S for †-terms S
#print axioms PiNColl.Term.full_all
#print axioms PiNColl.Term.isLinOn_FragS
#print axioms PiNColl.Term.ltAtom_tri_FragS
#print axioms PiNColl.Term.ltAtom_trans_FragS
#print axioms PiNColl.Term.ltAtom_iff_keyLtS
#print axioms PiNColl.Term.cmpOT_swap_FragS
#print axioms PiNColl.Term.cmpOT_eq_iff_FragS
#print axioms PiNColl.Term.cmpOT_trans_FragS
#print axioms PiNColl.Term.isLinOn_inOT_fragS
-- Notation/PsiF: the fragment with ψ_S^f for †-terms S and f = ∅ or {(d, ξ)}
#print axioms PiNColl.Term.F4.lxLt_iff_lexF
#print axioms PiNColl.Term.F4.full_all
#print axioms PiNColl.Term.F4.isLinOn_FragS
#print axioms PiNColl.Term.F4.ltAtom_tri_FragS
#print axioms PiNColl.Term.F4.ltAtom_trans_FragS
#print axioms PiNColl.Term.F4.ltAtom_iff_keyLtS
#print axioms PiNColl.Term.F4.ltAtom_sib_iff_lexF
#print axioms PiNColl.Term.F4.cmpOT_swap_FragS
#print axioms PiNColl.Term.F4.cmpOT_eq_iff_FragS
#print axioms PiNColl.Term.F4.cmpOT_trans_FragS
#print axioms PiNColl.Term.F4.isLinOn_inOT_fragF
