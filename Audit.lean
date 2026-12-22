import OrbitMass
import WindowJosephus
import PairedDescent
import PairedResidues
import PairDrop
import OffsetMerge
import MultiExit
import PairedClassReach
import ChainReadingSpec
import ChainReadingCollatz
import ChainReadingWords

-- 公开核验入口。请同时检查定理假设和公理依赖。
#check OrbitMass.index_balance
#print axioms OrbitMass.index_balance
#check OrbitMass.reset_floor
#print axioms OrbitMass.reset_floor
#check OrbitMass.rotation_factors
#print axioms OrbitMass.rotation_factors
#check OrbitMass.late_rotation
#print axioms OrbitMass.late_rotation
#check OrbitMass.profile_complexity
#print axioms OrbitMass.profile_complexity
#check OrbitMass.unbounded_iff_records
#print axioms OrbitMass.unbounded_iff_records
#check OrbitMass.height_iff_record
#print axioms OrbitMass.height_iff_record
#check OrbitMass.height_complexity
#print axioms OrbitMass.height_complexity
#check OrbitMass.quadratic_scales
#print axioms OrbitMass.quadratic_scales
#check OrbitMass.height_order
#print axioms OrbitMass.height_order
#check OrbitMass.height_josephus_order
#print axioms OrbitMass.height_josephus_order
#check OrbitMass.cycle_record_product
#print axioms OrbitMass.cycle_record_product
#check OrbitMass.overrun_border_law
#print axioms OrbitMass.overrun_border_law
#check OrbitMass.unbounded_iff_one_copy
#print axioms OrbitMass.unbounded_iff_one_copy
#check OrbitMass.collatz_iff_path_cut
#print axioms OrbitMass.collatz_iff_path_cut
#check OrbitMass.prefix_descent_sieve
#print axioms OrbitMass.prefix_descent_sieve
#check OrbitMass.next_complexity
#print axioms OrbitMass.next_complexity
#check OrbitMass.avoiding_complexity_46407
#print axioms OrbitMass.avoiding_complexity_46407
#check OrbitMass.height_of_sharp
#print axioms OrbitMass.height_of_sharp
#check OrbitMass.height_of_log_gap
#print axioms OrbitMass.height_of_log_gap
#check OrbitMass.PrimitiveWindows.tight_bridge
#print axioms OrbitMass.PrimitiveWindows.tight_bridge
#check OrbitMass.PrimitiveWindows.first_mismatch_iff
#print axioms OrbitMass.PrimitiveWindows.first_mismatch_iff
#check OrbitMass.PrimitiveWindows.first_mismatch_gap
#print axioms OrbitMass.PrimitiveWindows.first_mismatch_gap

#check PairedDescent.parameters
#print axioms PairedDescent.parameters
#check PairedDescent.many_pairs
#print axioms PairedDescent.many_pairs
#check PairedResidues.exact19
#print axioms PairedResidues.exact19
#check PairedResidues.counter128
#print axioms PairedResidues.counter128

#check PairDrop.mismatch_drop_iff
#print axioms PairDrop.mismatch_drop_iff
#check PairDrop.five_exceptions
#print axioms PairDrop.five_exceptions

#check OffsetMerge.first_overlap
#print axioms OffsetMerge.first_overlap
#check OffsetMerge.unbounded_gap
#print axioms OffsetMerge.unbounded_gap

#check OrbitMass.MultiExit.Slope.classify
#print axioms OrbitMass.MultiExit.Slope.classify
#check OrbitMass.MultiExit.Slope.corrected_count
#print axioms OrbitMass.MultiExit.Slope.corrected_count
#check OrbitMass.MultiExit.Slope.zero_short
#print axioms OrbitMass.MultiExit.Slope.zero_short
#check OrbitMass.MultiExit.Slope.one_extra
#print axioms OrbitMass.MultiExit.Slope.one_extra
#check OrbitMass.MultiExit.Slope.unique_extra
#print axioms OrbitMass.MultiExit.Slope.unique_extra
#check OrbitMass.MultiExit.Slope.stopping5754
#print axioms OrbitMass.MultiExit.Slope.stopping5754

#check PairedClassBridge.separate
#print axioms PairedClassBridge.separate
#check PairedClassBridge.zero_reduce
#print axioms PairedClassBridge.zero_reduce
#check PairedClassBridge.zero_iff
#print axioms PairedClassBridge.zero_iff
#check PairedClassBridge.affine_class
#print axioms PairedClassBridge.affine_class
#check PairedClassBridge.odd_solution
#print axioms PairedClassBridge.odd_solution
#check PairedClassBridge.position_class
#print axioms PairedClassBridge.position_class
#check PairedClassBridge.unique_rep
#print axioms PairedClassBridge.unique_rep

#check ChainReading.root_jnext
#print axioms ChainReading.root_jnext
#check ChainReading.root_spec
#print axioms ChainReading.root_spec
#check ChainReading.next_total
#print axioms ChainReading.next_total
#check ChainReading.next_root
#print axioms ChainReading.next_root
#check ChainReading.recover
#print axioms ChainReading.recover
#check ChainReading.next_unit
#print axioms ChainReading.next_unit
#check ChainReading.next_iff_affine
#print axioms ChainReading.next_iff_affine
#check ChainReading.next_iff_predecessor
#print axioms ChainReading.next_iff_predecessor
#check ChainReading.predecessor_finset_card
#print axioms ChainReading.predecessor_finset_card
#check ChainReading.smaller_unit_next_iff
#print axioms ChainReading.smaller_unit_next_iff
#check ChainReading.double_next
#print axioms ChainReading.double_next
#check ChainReading.next_mod_not_deterministic
#print axioms ChainReading.next_mod_not_deterministic
#check ChainReading.unit_next_mod_not_deterministic
#print axioms ChainReading.unit_next_mod_not_deterministic
#check ChainReading.finite_quotient_cannot_recognize_two
#print axioms ChainReading.finite_quotient_cannot_recognize_two
#check ChainReading.finite_unit_quotient_step_injective
#print axioms ChainReading.finite_unit_quotient_step_injective
#check ChainReading.finite_unit_quotient_collapses_basin
#print axioms ChainReading.finite_unit_quotient_collapses_basin
#check ChainReading.next_preserves_eventual_two
#print axioms ChainReading.next_preserves_eventual_two
#check ChainReading.eventual_two_iff_all_finite_unit_quotients
#print axioms ChainReading.eventual_two_iff_all_finite_unit_quotients
#check ChainReading.arbitrarily_long_increasing_unit_folded_prefix
#print axioms ChainReading.arbitrarily_long_increasing_unit_folded_prefix
#check ChainReading.twice_odd_folded_prefix_divisibility
#print axioms ChainReading.twice_odd_folded_prefix_divisibility
#check ChainReading.twice_odd_folded_prefix_iff
#print axioms ChainReading.twice_odd_folded_prefix_iff
#check ChainReading.no_infinite_twice_odd_folded_template
#print axioms ChainReading.no_infinite_twice_odd_folded_template
#check ChainReading.unit_branch_iff
#print axioms ChainReading.unit_branch_iff
#check ChainReading.unit_branch_within_three
#print axioms ChainReading.unit_branch_within_three
#check ChainReading.NextN
#print axioms ChainReading.NextN
#check ChainReading.two_unit_predecessors_at_four
#print axioms ChainReading.two_unit_predecessors_at_four
#check ChainReading.reverse_level_exponential
#print axioms ChainReading.reverse_level_exponential
#check ChainReading.next_source_le_double
#print axioms ChainReading.next_source_le_double
#check ChainReading.nextN_source_le
#print axioms ChainReading.nextN_source_le
#check ChainReading.reverse_level_exponential_bounded
#print axioms ChainReading.reverse_level_exponential_bounded
#check ChainReading.next_target_multiple_three
#print axioms ChainReading.next_target_multiple_three
#check ChainReading.nextN_target_multiple_three
#print axioms ChainReading.nextN_target_multiple_three
#check ChainReading.next_from_multiple_three_enters_unit_iff
#print axioms ChainReading.next_from_multiple_three_enters_unit_iff
#check ChainReading.nextN_multiple_three_iff_lt_factorization
#print axioms ChainReading.nextN_multiple_three_iff_lt_factorization
#check ChainReading.entry_predecessor_iff
#print axioms ChainReading.entry_predecessor_iff
#check ChainReading.entry_ray_iff
#print axioms ChainReading.entry_ray_iff
#check ChainReading.unit_predecessor_finset_card
#print axioms ChainReading.unit_predecessor_finset_card
#check ChainReading.root_pair_predecessor_finset_card
#print axioms ChainReading.root_pair_predecessor_finset_card
#check ChainReading.nextN_to_root_pair_iff
#print axioms ChainReading.nextN_to_root_pair_iff
#check ChainReading.first_root_pair_unique
#print axioms ChainReading.first_root_pair_unique
#check ChainReading.nextN_after_first_root_pair_iff
#print axioms ChainReading.nextN_after_first_root_pair_iff
#check ChainReading.outerRayEquiv
#print axioms ChainReading.outerRayEquiv
#check ChainReading.graftedDecode
#print axioms ChainReading.graftedDecode
#check ChainReading.graftedDecode_next_iff
#print axioms ChainReading.graftedDecode_next_iff
#check ChainReading.graftedDecode_nextN
#print axioms ChainReading.graftedDecode_nextN
#check ChainReading.next_iff_exists_odd_count
#print axioms ChainReading.next_iff_exists_odd_count
#check ChainReading.nextWithOddCount_iff_affine
#print axioms ChainReading.nextWithOddCount_iff_affine
#check ChainReading.nextWithOddCount_eq_factorization
#print axioms ChainReading.nextWithOddCount_eq_factorization
#check ChainReading.same_odd_count_affine_difference
#print axioms ChainReading.same_odd_count_affine_difference
#check ChainReading.same_odd_labels_difference
#print axioms ChainReading.same_odd_labels_difference
#check ChainReading.same_odd_labels_start_gap
#print axioms ChainReading.same_odd_labels_start_gap
#check ChainReading.same_infinite_odd_labels_start
#print axioms ChainReading.same_infinite_odd_labels_start
#check ChainReading.eventually_periodic_odd_labels_iff
#print axioms ChainReading.eventually_periodic_odd_labels_iff
#check ChainReading.hasOddLabelWord_iff_modEq
#print axioms ChainReading.hasOddLabelWord_iff_modEq
#check ChainReading.exists_hasOddLabelWord
#print axioms ChainReading.exists_hasOddLabelWord
#check ChainReading.oddLabelWord_exact_class
#print axioms ChainReading.oddLabelWord_exact_class
#check ChainReading.no_infinite_zero_odd_labels
#print axioms ChainReading.no_infinite_zero_odd_labels
#check ChainReading.all_prefixes_iff_infinite_odd_labels
#print axioms ChainReading.all_prefixes_iff_infinite_odd_labels
#check ChainReading.leastOddPrefixStart_monotone
#print axioms ChainReading.leastOddPrefixStart_monotone
#check ChainReading.infinite_odd_labels_iff_bounded_minima
#print axioms ChainReading.infinite_odd_labels_iff_bounded_minima
#check ChainReading.nextWithOddCount_citer
#print axioms ChainReading.nextWithOddCount_citer
#check ChainReading.nextWithOddCount_TcIter
#print axioms ChainReading.nextWithOddCount_TcIter
#check ChainReading.graftedNext_citer_exact
#print axioms ChainReading.graftedNext_citer_exact
#check ChainReading.graftedSteps_iff_exists_count
#print axioms ChainReading.graftedSteps_iff_exists_count
#check ChainReading.graftedCountedSteps_clocks
#print axioms ChainReading.graftedCountedSteps_clocks
#check ChainReading.graftedCountedSteps_unique
#print axioms ChainReading.graftedCountedSteps_unique
#check ChainReading.root_splice_iff
#print axioms ChainReading.root_splice_iff
#check ChainReading.rootPairEquiv
#print axioms ChainReading.rootPairEquiv
#check ChainReading.rootPairEquiv_next_iff
#print axioms ChainReading.rootPairEquiv_next_iff
#check ChainReading.RootPairSteps
#print axioms ChainReading.RootPairSteps
#check ChainReading.rootPairEquiv_nextN
#print axioms ChainReading.rootPairEquiv_nextN
#check ChainReading.root_pair_reverse_level_exponential
#print axioms ChainReading.root_pair_reverse_level_exponential
#check ChainReading.root_path_iff
#print axioms ChainReading.root_path_iff
#check ChainReading.root_bounded_iff_eventually_periodic
#print axioms ChainReading.root_bounded_iff_eventually_periodic
#check ChainReading.root_pairs_escape_of_not_eventually_periodic
#print axioms ChainReading.root_pairs_escape_of_not_eventually_periodic
#check ChainReading.collatz_iff_root_path_hits_one
#print axioms ChainReading.collatz_iff_root_path_hits_one
#check ChainReading.collatz_iff_grafted_reaches_two
#print axioms ChainReading.collatz_iff_grafted_reaches_two
#check ChainReading.cover
#print axioms ChainReading.cover
#check ChainReading.disperse
#print axioms ChainReading.disperse
#check ChainReading.disperse_closed
#print axioms ChainReading.disperse_closed
#check ChainReading.disperse_even_roots
#print axioms ChainReading.disperse_even_roots
#check ChainReading.cycle_bound
#print axioms ChainReading.cycle_bound
