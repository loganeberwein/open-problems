import Hypergraph5.Q5
import Hypergraph5.Conditional
import Hypergraph5
import Hypergraph5.Conjectures
import Hypergraph5.Finish
import Hypergraph5.Greedy
import Hypergraph5.GreedyProb
import Hypergraph5.Indep4
import Hypergraph5.Target11
import Hypergraph5.Target2
import Hypergraph5.Target4Sup
import Hypergraph5.Theta3
import Hypergraph5.PairGadget
import Hypergraph5.Theta6Base
import Hypergraph5.Greedy5

open Hypergraph

#check Hypergraph.theorem1
#print axioms Hypergraph.theorem1
#check Hypergraph.corollary1
#print axioms Hypergraph.corollary1
#check Hypergraph.corollary2
#print axioms Hypergraph.corollary2
#check Hypergraph.lemmaA
#print axioms Hypergraph.lemmaA
#check Hypergraph.lemmaB
#print axioms Hypergraph.lemmaB
#check Hypergraph.lemmaC
#print axioms Hypergraph.lemmaC
#check Hypergraph.gadget
#print axioms Hypergraph.gadget
#check Hypergraph.F_uniform
#print axioms Hypergraph.F_uniform
#check Hypergraph.F_regular
#print axioms Hypergraph.F_regular
#check Hypergraph.F_τ
#print axioms Hypergraph.F_τ
#check Hypergraph.F_theorem1_sharp
#print axioms Hypergraph.F_theorem1_sharp
#check Hypergraph.F_corollary2_sharp
#print axioms Hypergraph.F_corollary2_sharp
#check Hypergraph.F_edges_eq_labelClasses
#print axioms Hypergraph.F_edges_eq_labelClasses
#check Hypergraph.F_card_V
#print axioms Hypergraph.F_card_V
#check Hypergraph.F_card_E
#print axioms Hypergraph.F_card_E
#check Hypergraph.isGreatest_ratios3
#print axioms Hypergraph.isGreatest_ratios3
#check Hypergraph.theta35
#print axioms Hypergraph.theta35
#check Hypergraph.G8_τ
#print axioms Hypergraph.G8_τ
#check Hypergraph.G8_theorem1_sharp
#print axioms Hypergraph.G8_theorem1_sharp
#check Hypergraph.theorem2
#print axioms Hypergraph.theorem2
#check Hypergraph.fourRegular
#print axioms Hypergraph.fourRegular
#check Hypergraph.fourRegular_strong
#print axioms Hypergraph.fourRegular_strong
#check Hypergraph.fourRegular_all
#print axioms Hypergraph.fourRegular_all
#check Hypergraph.fourRegular_asymptotic
#print axioms Hypergraph.fourRegular_asymptotic
#check Hypergraph.fourRegular_sup
#print axioms Hypergraph.fourRegular_sup
#check Hypergraph.sSup_ratios4_le
#print axioms Hypergraph.sSup_ratios4_le
#check Hypergraph.theorem3
#print axioms Hypergraph.theorem3
#check Hypergraph.F_vertex_minT
#print axioms Hypergraph.F_vertex_minT
#check Hypergraph.Hk_uniform
#print axioms Hypergraph.Hk_uniform
#check Hypergraph.Hk_connected
#print axioms Hypergraph.Hk_connected
#check Hypergraph.Hk_card_V
#print axioms Hypergraph.Hk_card_V
#check Hypergraph.Hk_card_E
#print axioms Hypergraph.Hk_card_E
#check Hypergraph.Hk_τ_ge
#print axioms Hypergraph.Hk_τ_ge
#check Hypergraph.Hk_τ
#print axioms Hypergraph.Hk_τ
#check Hypergraph.Hk_identity
#print axioms Hypergraph.Hk_identity
#check Hypergraph.q_lower
#print axioms Hypergraph.q_lower
#check Hypergraph.q_upper
#print axioms Hypergraph.q_upper
#check Hypergraph.erdos_tuza_q5
#print axioms Hypergraph.erdos_tuza_q5
#check Hypergraph.link_connected
#print axioms Hypergraph.link_connected
#check Hypergraph.le_τ_link
#print axioms Hypergraph.le_τ_link
#check Hypergraph.link_n_add_m
#print axioms Hypergraph.link_n_add_m
#check Hypergraph.linking_lemma
#print axioms Hypergraph.linking_lemma
#check Hypergraph.linking_violates
#print axioms Hypergraph.linking_violates
#check Hypergraph.q_requires_sixteen
#print axioms Hypergraph.q_requires_sixteen
#check Hypergraph.linking_asymptotic
#print axioms Hypergraph.linking_asymptotic
#check Hypergraph.q_requires_sixteen_asymptotic
#print axioms Hypergraph.q_requires_sixteen_asymptotic
#check Hypergraph.section5
#print axioms Hypergraph.section5
#check Hypergraph.X9_τ
#print axioms Hypergraph.X9_τ
#check Hypergraph.X9_critical
#print axioms Hypergraph.X9_critical
#check Hypergraph.X9_maxDeg
#print axioms Hypergraph.X9_maxDeg
#check Hypergraph.X9_deg_four
#print axioms Hypergraph.X9_deg_four
#check Hypergraph.X9_delV_connected
#print axioms Hypergraph.X9_delV_connected
#check Hypergraph.X9_delV_τ
#print axioms Hypergraph.X9_delV_τ
#check Hypergraph.X9_delV_critical
#print axioms Hypergraph.X9_delV_critical
#check Hypergraph.theoremC
#print axioms Hypergraph.theoremC
#check Hypergraph.theoremC_add
#print axioms Hypergraph.theoremC_add
#check Hypergraph.corollaryC
#print axioms Hypergraph.corollaryC
#check Hypergraph.theoremD
#print axioms Hypergraph.theoremD
#check Hypergraph.tuza_upper
#print axioms Hypergraph.tuza_upper
#check Hypergraph.tuza_lower_block
#print axioms Hypergraph.tuza_lower_block
#check Hypergraph.c5_lower
#print axioms Hypergraph.c5_lower
#check Hypergraph.c5_upper
#print axioms Hypergraph.c5_upper
#check Hypergraph.Y30_edges
#print axioms Hypergraph.Y30_edges
#check Hypergraph.Y30_card_V
#print axioms Hypergraph.Y30_card_V
#check Hypergraph.Y30_card_E
#print axioms Hypergraph.Y30_card_E
#check Hypergraph.Y30_regular
#print axioms Hypergraph.Y30_regular
#check Hypergraph.Y30_linear
#print axioms Hypergraph.Y30_linear
#check Hypergraph.Y30_τ
#print axioms Hypergraph.Y30_τ
#check Hypergraph.Y30_critical
#print axioms Hypergraph.Y30_critical
#check Hypergraph.Y30_delV_τ
#print axioms Hypergraph.Y30_delV_τ
#check Hypergraph.Y30_delV_critical
#print axioms Hypergraph.Y30_delV_critical
#check Hypergraph.Y30_delV_connected
#print axioms Hypergraph.Y30_delV_connected

-- Targets 14–16: every new theorem
#check Hypergraph.toK_τ
#print axioms Hypergraph.toK_τ
#check HypergraphK.ext'
#print axioms HypergraphK.ext'
#check HypergraphK.edge_nonempty
#print axioms HypergraphK.edge_nonempty
#check HypergraphK.mem_transversals
#print axioms HypergraphK.mem_transversals
#check HypergraphK.τ_le
#print axioms HypergraphK.τ_le
#check HypergraphK.exists_minT
#print axioms HypergraphK.exists_minT
#check HypergraphK.le_τ
#print axioms HypergraphK.le_τ
#check HypergraphK.τ_mono
#print axioms HypergraphK.τ_mono
#check HypergraphK.τ_delE_le
#print axioms HypergraphK.τ_delE_le
#check HypergraphK.τ_le_delV
#print axioms HypergraphK.τ_le_delV
#check HypergraphK.τ_le_delE
#print axioms HypergraphK.τ_le_delE
#check HypergraphK.τ_of_E_empty
#print axioms HypergraphK.τ_of_E_empty
#check HypergraphK.restrict_V
#print axioms HypergraphK.restrict_V
#check HypergraphK.mem_restrict_E
#print axioms HypergraphK.mem_restrict_E
#check HypergraphK.Closed.mono
#print axioms HypergraphK.Closed.mono
#check HypergraphK.Closed.sub_of_mem
#print axioms HypergraphK.Closed.sub_of_mem
#check HypergraphK.IsPartition.mem_part
#print axioms HypergraphK.IsPartition.mem_part
#check HypergraphK.IsPartition.part_subset
#print axioms HypergraphK.IsPartition.part_subset
#check HypergraphK.IsPartition.eq_of_mem
#print axioms HypergraphK.IsPartition.eq_of_mem
#check HypergraphK.IsPartition.edge_part
#print axioms HypergraphK.IsPartition.edge_part
#check HypergraphK.IsPartition.sum_card_V
#print axioms HypergraphK.IsPartition.sum_card_V
#check HypergraphK.IsPartition.sum_card_E
#print axioms HypergraphK.IsPartition.sum_card_E
#check HypergraphK.IsPartition.isTransversal_biUnion
#print axioms HypergraphK.IsPartition.isTransversal_biUnion
#check HypergraphK.IsPartition.isTransversal_inter
#print axioms HypergraphK.IsPartition.isTransversal_inter
#check HypergraphK.IsPartition.sum_card_inter_le
#print axioms HypergraphK.IsPartition.sum_card_inter_le
#check HypergraphK.IsPartition.sum_τ
#print axioms HypergraphK.IsPartition.sum_τ
#check HypergraphK.IsPartition.card_biUnion_le_τ
#print axioms HypergraphK.IsPartition.card_biUnion_le_τ
#check HypergraphK.Linked.symm'
#print axioms HypergraphK.Linked.symm'
#check HypergraphK.reach_symm
#print axioms HypergraphK.reach_symm
#check HypergraphK.mem_compOf
#print axioms HypergraphK.mem_compOf
#check HypergraphK.mem_compOf_self
#print axioms HypergraphK.mem_compOf_self
#check HypergraphK.compOf_subset
#print axioms HypergraphK.compOf_subset
#check HypergraphK.closed_compOf
#print axioms HypergraphK.closed_compOf
#check HypergraphK.compOf_subset_of_closed
#print axioms HypergraphK.compOf_subset_of_closed
#check HypergraphK.compOf_eq_of_mem
#print axioms HypergraphK.compOf_eq_of_mem
#check HypergraphK.mem_comps
#print axioms HypergraphK.mem_comps
#check HypergraphK.compOf_mem_comps
#print axioms HypergraphK.compOf_mem_comps
#check HypergraphK.comp_eq_compOf
#print axioms HypergraphK.comp_eq_compOf
#check HypergraphK.comp_nonempty
#print axioms HypergraphK.comp_nonempty
#check HypergraphK.comp_subset
#print axioms HypergraphK.comp_subset
#check HypergraphK.comp_closed
#print axioms HypergraphK.comp_closed
#check HypergraphK.comp_minimal
#print axioms HypergraphK.comp_minimal
#check HypergraphK.isPartition_comps
#print axioms HypergraphK.isPartition_comps
#check HypergraphK.connected_iff
#print axioms HypergraphK.connected_iff
#check HypergraphK.connected_restrict
#print axioms HypergraphK.connected_restrict
#check HypergraphK.comp_persists
#print axioms HypergraphK.comp_persists
#check HypergraphK.exists_edge_of_big
#print axioms HypergraphK.exists_edge_of_big
#check HypergraphK.lemmaA
#print axioms HypergraphK.lemmaA
#check HypergraphK.exists_critical
#print axioms HypergraphK.exists_critical
#check HypergraphK.critical_restrict
#print axioms HypergraphK.critical_restrict
#check HypergraphK.exists_setup
#print axioms HypergraphK.exists_setup
#check HypergraphK.Setup.E_sub_H
#print axioms HypergraphK.Setup.E_sub_H
#check HypergraphK.Setup.not_mem_V
#print axioms HypergraphK.Setup.not_mem_V
#check HypergraphK.Setup.no_choice
#print axioms HypergraphK.Setup.no_choice
#check HypergraphK.Setup.choice
#print axioms HypergraphK.Setup.choice
#check HypergraphK.lemmaB
#print axioms HypergraphK.lemmaB
#check HypergraphK.sum_big_τ
#print axioms HypergraphK.sum_big_τ
#check HypergraphK.sum_big_E
#print axioms HypergraphK.sum_big_E
#check HypergraphK.lemmaC
#print axioms HypergraphK.lemmaC
#check HypergraphK.length_oddTriples
#print axioms HypergraphK.length_oddTriples
#check HypergraphK.card_filter_getD
#print axioms HypergraphK.card_filter_getD
#check HypergraphK.card_oddEdge
#print axioms HypergraphK.card_oddEdge
#check HypergraphK.getD_oddTriples_base
#print axioms HypergraphK.getD_oddTriples_base
#check HypergraphK.getD_oddTriples_mem
#print axioms HypergraphK.getD_oddTriples_mem
#check HypergraphK.mem_oddEdge
#print axioms HypergraphK.mem_oddEdge
#check HypergraphK.oddEdge_injOn
#print axioms HypergraphK.oddEdge_injOn
#check HypergraphK.Fodd_card_V
#print axioms HypergraphK.Fodd_card_V
#check HypergraphK.Fodd_card_E
#print axioms HypergraphK.Fodd_card_E
#check HypergraphK.Fodd_uniform
#print axioms HypergraphK.Fodd_uniform
#check HypergraphK.Fodd_regular
#print axioms HypergraphK.Fodd_regular
#check HypergraphK.three_le_of_pairs
#print axioms HypergraphK.three_le_of_pairs
#check HypergraphK.Fodd_transversal
#print axioms HypergraphK.Fodd_transversal
#check HypergraphK.Fodd_pairs
#print axioms HypergraphK.Fodd_pairs
#check HypergraphK.Fodd_τ
#print axioms HypergraphK.Fodd_τ
#check HypergraphK.Fodd_sharp
#print axioms HypergraphK.Fodd_sharp
#check HypergraphK.sharp_every_odd
#print axioms HypergraphK.sharp_every_odd
#check HypergraphK.Fodd_one_check
#print axioms HypergraphK.Fodd_one_check
#check HypergraphK.Fodd_one_τ
#print axioms HypergraphK.Fodd_one_τ
#check HypergraphK.sum_deg
#print axioms HypergraphK.sum_deg
#check HypergraphK.IsPartition.sum_Ψ
#print axioms HypergraphK.IsPartition.sum_Ψ
#check HypergraphK.exists_reduced
#print axioms HypergraphK.exists_reduced
#check HypergraphK.theoremR
#print axioms HypergraphK.theoremR

-- Target 17: every new theorem
#check Hypergraph.T17.noTr_sound
#print axioms Hypergraph.T17.noTr_sound
#check Hypergraph.T17.le_τ_of_noTr
#print axioms Hypergraph.T17.le_τ_of_noTr
#check Hypergraph.T17.TauCert.tau
#print axioms Hypergraph.T17.TauCert.tau
#check Hypergraph.T17.connected_of_grow
#print axioms Hypergraph.T17.connected_of_grow
#check Hypergraph.T17.Cert.spec
#print axioms Hypergraph.T17.Cert.spec
#check Hypergraph.T17.J_cert
#print axioms Hypergraph.T17.J_cert
#check Hypergraph.T17.J_connected_critical
#print axioms Hypergraph.T17.J_connected_critical
#check Hypergraph.T17.J_degrees
#print axioms Hypergraph.T17.J_degrees
#check Hypergraph.T17.J_pairs
#print axioms Hypergraph.T17.J_pairs
#check Hypergraph.T17.Jv_cert
#print axioms Hypergraph.T17.Jv_cert
#check Hypergraph.T17.J_delV
#print axioms Hypergraph.T17.J_delV
#check Hypergraph.T17.Hstar_cert
#print axioms Hypergraph.T17.Hstar_cert
#check Hypergraph.T17.Hstar_connected_critical
#print axioms Hypergraph.T17.Hstar_connected_critical
#check Hypergraph.T17.Hstar_degrees
#print axioms Hypergraph.T17.Hstar_degrees
#check Hypergraph.T17.Hstar0_cert
#print axioms Hypergraph.T17.Hstar0_cert
#check Hypergraph.T17.Hstar_delV_zero
#print axioms Hypergraph.T17.Hstar_delV_zero
#check Hypergraph.T17.A_τ
#print axioms Hypergraph.T17.A_τ
#check Hypergraph.T17.A_regular
#print axioms Hypergraph.T17.A_regular
#check Hypergraph.T17.B_τ
#print axioms Hypergraph.T17.B_τ
#check Hypergraph.T17.T_τ
#print axioms Hypergraph.T17.T_τ
#check Hypergraph.T17.weight_eq
#print axioms Hypergraph.T17.weight_eq
#check Hypergraph.T17.weight_Hstar
#print axioms Hypergraph.T17.weight_Hstar
#check Hypergraph.T17.weight_Hstar0
#print axioms Hypergraph.T17.weight_Hstar0
#check Hypergraph.T17.weight_F
#print axioms Hypergraph.T17.weight_F
#check Hypergraph.T17.weight_A
#print axioms Hypergraph.T17.weight_A
#check Hypergraph.T17.weight_B
#print axioms Hypergraph.T17.weight_B
#check Hypergraph.T17.certificate
#print axioms Hypergraph.T17.certificate
#check Hypergraph.T17.no_weight
#print axioms Hypergraph.T17.no_weight

-- Target 18: every new theorem
#check Hypergraph.F'_uniform
#print axioms Hypergraph.F'_uniform
#check Hypergraph.F'_cards
#print axioms Hypergraph.F'_cards
#check Hypergraph.F'_regular
#print axioms Hypergraph.F'_regular
#check Hypergraph.F'_cert
#print axioms Hypergraph.F'_cert
#check Hypergraph.F'_connected_critical
#print axioms Hypergraph.F'_connected_critical
#check Hypergraph.F'_sharp
#print axioms Hypergraph.F'_sharp
#check Hypergraph.HasMeet.map
#print axioms Hypergraph.HasMeet.map
#check Hypergraph.F'_not_iso_F
#print axioms Hypergraph.F'_not_iso_F
#check Hypergraph.τ_restrict_le
#print axioms Hypergraph.τ_restrict_le
#check Hypergraph.gadgetΦ_bounded
#print axioms Hypergraph.gadgetΦ_bounded
#check Hypergraph.section5_bounded
#print axioms Hypergraph.section5_bounded
#check Hypergraph.violator_bounds
#print axioms Hypergraph.violator_bounds
#check Hypergraph.minimal_violator
#print axioms Hypergraph.minimal_violator
#check Hypergraph.sixteen_of_τ_le_nine
#print axioms Hypergraph.sixteen_of_τ_le_nine

-- Targets 19–22: every new theorem
#check LemmaE.mem_indeps
#print axioms LemmaE.mem_indeps
#check LemmaE.mem_maxIndeps
#print axioms LemmaE.mem_maxIndeps
#check LemmaE.maxIndeps_nonempty
#print axioms LemmaE.maxIndeps_nonempty
#check LemmaE.count
#print axioms LemmaE.count
#check LemmaE.lemmaE
#print axioms LemmaE.lemmaE
#check Hypergraph.five_mul_card_E_add_D₃
#print axioms Hypergraph.five_mul_card_E_add_D₃
#check Hypergraph.eighteen_of_indep4
#print axioms Hypergraph.eighteen_of_indep4
#check Hypergraph.henningYeo_of_indep4
#print axioms Hypergraph.henningYeo_of_indep4
#check Hypergraph.target19_one
#print axioms Hypergraph.target19_one
#check Hypergraph.deg_delV_le
#print axioms Hypergraph.deg_delV_le
#check Hypergraph.induct_delV
#print axioms Hypergraph.induct_delV
#check Hypergraph.henningYeo_noTwoBig
#print axioms Hypergraph.henningYeo_noTwoBig
#check Hypergraph.henningYeo_fewBig
#print axioms Hypergraph.henningYeo_fewBig
#check Hypergraph.eightyFive
#print axioms Hypergraph.eightyFive
#check Hypergraph.Clique14.filter_meeting
#print axioms Hypergraph.Clique14.filter_meeting
#check Hypergraph.Clique14.point_four
#print axioms Hypergraph.Clique14.point_four
#check Hypergraph.Clique14.through
#print axioms Hypergraph.Clique14.through
#check Hypergraph.Clique14.trace_ge_two
#print axioms Hypergraph.Clique14.trace_ge_two
#check Hypergraph.Clique14.sum_traces
#print axioms Hypergraph.Clique14.sum_traces
#check Hypergraph.Clique14.card_meeting
#print axioms Hypergraph.Clique14.card_meeting
#check Hypergraph.Clique14.hitting
#print axioms Hypergraph.Clique14.hitting
#check Hypergraph.sharper_of_no_clique
#print axioms Hypergraph.sharper_of_no_clique
#check Hypergraph.sharper
#print axioms Hypergraph.sharper
#check Hypergraph.twoSeventy_D₃
#print axioms Hypergraph.twoSeventy_D₃
#check Hypergraph.twoSeventy
#print axioms Hypergraph.twoSeventy
#check Hypergraph.twoFortyThree
#print axioms Hypergraph.twoFortyThree
#check HypergraphK.sharp37
#print axioms HypergraphK.sharp37
#check HypergraphK.bddAbove_ratios37
#print axioms HypergraphK.bddAbove_ratios37
#check HypergraphK.theta37_ge
#print axioms HypergraphK.theta37_ge
#check HypergraphK.SB_regular
#print axioms HypergraphK.SB_regular
#check HypergraphK.SB_transversal
#print axioms HypergraphK.SB_transversal
#check HypergraphK.SB_two
#print axioms HypergraphK.SB_two
#check HypergraphK.SB_τ
#print axioms HypergraphK.SB_τ
#check HypergraphK.T27_cards
#print axioms HypergraphK.T27_cards
#check HypergraphK.T27_maxDeg
#print axioms HypergraphK.T27_maxDeg
#check HypergraphK.T27_transversal
#print axioms HypergraphK.T27_transversal
#check HypergraphK.copy_two
#print axioms HypergraphK.copy_two
#check HypergraphK.T27_τ
#print axioms HypergraphK.T27_τ
#check HypergraphK.T27_obstruction
#print axioms HypergraphK.T27_obstruction

-- TraceHitting, the conjectures at k = 5, Theorem B
#check TH.traceHitting
#print axioms TH.traceHitting
#check Hypergraph.sharper_unconditional
#print axioms Hypergraph.sharper_unconditional
#check Hypergraph.twoSeventy_unconditional
#print axioms Hypergraph.twoSeventy_unconditional
#check Hypergraph.twoFortyThree_unconditional
#print axioms Hypergraph.twoFortyThree_unconditional
#check Hypergraph.fourRegular_fortySix
#print axioms Hypergraph.fourRegular_fortySix
#check Hypergraph.sSup_ratios4_le_fortySix
#print axioms Hypergraph.sSup_ratios4_le_fortySix
#check Hypergraph.c5_upper_fortySix
#print axioms Hypergraph.c5_upper_fortySix
#check furedi_three
#print axioms furedi_three
#check Hypergraph.west_bound_five
#print axioms Hypergraph.west_bound_five
#check Hypergraph.conjecture13_five
#print axioms Hypergraph.conjecture13_five
#check Hypergraph.conjecture19_five
#print axioms Hypergraph.conjecture19_five
#check Hypergraph.criterion
#print axioms Hypergraph.criterion
#check Hypergraph.exists_indep_Q
#print axioms Hypergraph.exists_indep_Q
#check Hypergraph.theoremB
#print axioms Hypergraph.theoremB
#check Hypergraph.theoremC_girth
#print axioms Hypergraph.theoremC_girth
#print axioms Hypergraph.le_of_admissible
#print axioms Hypergraph.q5_lower
#print axioms Hypergraph.q5_upper
#print axioms Hypergraph.q5_le_c5
#print axioms Hypergraph.q5_gt_of_violator
#print axioms Hypergraph.sixteen_of_q5_eq
#print axioms Shannon.shannon
#print axioms HypergraphK.cm7
#print axioms HypergraphK.theta37_le_CM
#print axioms HypergraphK.conjecture13_attained
#print axioms furedi_three

#check Hypergraph.section5_connected_critical
#print axioms Hypergraph.section5_connected_critical

-- Further theorems listed in the READMEs; those in `Conditional.lean` take their hypothesis as an argument.
section
open Hypergraph HypergraphK
#print axioms west_bound_five_multi
#print axioms exists_indep_sixteen
#print axioms gadgetΦ
#print axioms theoremA
#print axioms fiveUniform_143
#print axioms fourRegular_143
#print axioms theta37_bound
#print axioms theta37_le
end

-- Named in a README or paper (scripts/check_axiom_coverage.py).
#print axioms Hypergraph.F_connected
#print axioms Hypergraph.Greedy.exists_indep_girth
#print axioms Hypergraph.Greedy.one_eighth_lt_integral
#print axioms Hypergraph.Pair.lemmaD
#print axioms Hypergraph.clique_le_five
#print axioms Hypergraph.conjecture13_five_multi
#print axioms Hypergraph.exists_indep4_low
#print axioms Hypergraph.exists_indep_sixteen
#print axioms Hypergraph.five_E_le
#print axioms Hypergraph.theoremA
#print axioms Hypergraph.west_bound_five_multi
#print axioms HypergraphK.six_tau_le
#print axioms HypergraphK.defect_ge_six
#print axioms HypergraphK.hy_thm9_consequence
#print axioms HypergraphK.theta37_le
#print axioms HypergraphK.two_classes
#print axioms HypergraphK.small_trace
#print axioms HypergraphK.typeI
#print axioms HypergraphK.theta37_bound
#print axioms HypergraphK.sum_defect
#print axioms HypergraphK.defect_setup
#print axioms HypergraphK.split
#print axioms HypergraphK.forced_apart
#print axioms HypergraphK.pair_gadget
#print axioms HypergraphK.sum_deg_eq_mul
#print axioms HypergraphK.defect_eq_sum
#print axioms HypergraphK.defect_nonneg
#print axioms HypergraphK.two_k_le_defect_of_one
#print axioms HypergraphK.three_edges_card
#print axioms Hypergraph.a9_mono
#print axioms Hypergraph.gain_formula
#print axioms Hypergraph.sum_deg_Y
#print axioms Hypergraph.weighted_isolation
#print axioms Hypergraph.isolation
#print axioms Hypergraph.reduce
#print axioms Hypergraph.margin_neg_of_minimal
#print axioms Hypergraph.of_weight_bound
#print axioms Hypergraph.margin_pos_of_deg_five
#print axioms Hypergraph.blocking
#print axioms Hypergraph.theorem16
#print axioms Hypergraph.theorem17
#print axioms Hypergraph.theorem18
#print axioms Hypergraph.theorem20_general
#print axioms Hypergraph.theorem20
#print axioms Hypergraph.theorem21
#print axioms Hypergraph.lemma22
#print axioms Hypergraph.noTwelve_maxDegree_four
#print axioms Hypergraph.noTwelve_N5
#print axioms Hypergraph.noTwelve_N6
#print axioms Hypergraph.noTwelve_N7
#print axioms Hypergraph.Greedy5.T_antitone
#print axioms Hypergraph.Greedy5.A_fixed
#print axioms Hypergraph.Greedy5.Ak_sandwich
#print axioms Hypergraph.Greedy5.Ak_mono
#print axioms Hypergraph.Greedy5.ball_mono
#print axioms Hypergraph.Greedy5.mem_ball_succ
#print axioms Hypergraph.Greedy5.Ak_local
#print axioms Hypergraph.Greedy5.rejected_isTransversal
#print axioms Hypergraph.Greedy5.τ_le_rejected
#print axioms Hypergraph.Greedy5.τ_le_truncation
#print axioms Hypergraph.Greedy5.mem_V_of_deg_pos
#print axioms Hypergraph.Greedy5.degree_drop
#print axioms Hypergraph.Greedy5.deg_le_four_of_minimal
#print axioms Hypergraph.Greedy5.blockF_maximal_free
#print axioms Hypergraph.Greedy5.blockF'_maximal_free
#print axioms Hypergraph.Greedy5.hall_of_discharging
#print axioms Hypergraph.Greedy5.layer_cake
#print axioms Hypergraph.Greedy5.discharging_of_hall
#print axioms Hypergraph.Greedy5.discharging_iff_hall
#print axioms Hypergraph.Greedy5.val_of_mem
#print axioms Hypergraph.Greedy5.rank_lt_iff
#print axioms Hypergraph.Greedy5.exists_edge_below_of_rejected
#print axioms Hypergraph.Greedy5.ν_Iio
#print axioms Hypergraph.Greedy5.μ_coord_lt
#print axioms Hypergraph.Greedy5.μ_all_lt
#print axioms Hypergraph.Greedy5.μ_no_block
#print axioms Hypergraph.Greedy5.integral_ν
#print axioms Hypergraph.Greedy5.rejection_bound
#print axioms Hypergraph.Greedy5.integral_one_edge
#print axioms Hypergraph.Greedy5.integral_two_edges
#print axioms Hypergraph.Greedy5.rejection_bound_small
#print axioms Hypergraph.Greedy5.bT_continuous
#print axioms Hypergraph.Greedy5.cT_continuous
#print axioms Hypergraph.Greedy5.base_mem
#print axioms Hypergraph.Greedy5.integral_unit_bounds
#print axioms Hypergraph.Greedy5.bT_mem
#print axioms Hypergraph.Greedy5.cT_mem
#print axioms Hypergraph.Greedy5.PT_mono_d₂
#print axioms Hypergraph.Greedy5.PT_anti_d₁
#print axioms Hypergraph.Greedy5.meas_section
#print axioms Hypergraph.Greedy5.prob_open
#print axioms Hypergraph.Greedy5.meas_open
#print axioms Hypergraph.Greedy5.cond_open
#print axioms Hypergraph.Greedy5.prob_root
#print axioms Hypergraph.Greedy5.prob_node
#print axioms Hypergraph.Greedy5.dep_node
#print axioms Hypergraph.Greedy5.meas_node
#print axioms Hypergraph.Greedy5.T_of_edges
#print axioms Hypergraph.Greedy5.TreeBall.co_inj
#print axioms Hypergraph.Greedy5.TreeBall.mem_S₂
#print axioms Hypergraph.Greedy5.TreeBall.mem_S₁
#print axioms Hypergraph.Greedy5.TreeBall.S₂_disj
#print axioms Hypergraph.Greedy5.TreeBall.S₁_disj
#print axioms Hypergraph.Greedy5.TreeBall.children₃
#print axioms Hypergraph.Greedy5.TreeBall.children₂
#print axioms Hypergraph.Greedy5.TreeBall.children₁
#print axioms Hypergraph.Greedy5.TreeBall.Ak_three
#print axioms Hypergraph.Greedy5.TreeBall.prob_A₃
