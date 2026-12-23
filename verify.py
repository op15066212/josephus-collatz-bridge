"""在 lake build 后核验 Audit.lean 的指定声明。仅需 Python 3.10+ 标准库。"""
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import TextIO

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

# 与 Audit.lean 独立维护：只改审计文件、用其他定理补足数量，不能通过。
REQUIRED = (
    'OrbitMass.index_balance',
    'OrbitMass.reset_floor',
    'OrbitMass.rotation_factors',
    'OrbitMass.late_rotation',
    'OrbitMass.profile_complexity',
    'OrbitMass.unbounded_iff_records',
    'OrbitMass.height_iff_record',
    'OrbitMass.height_complexity',
    'OrbitMass.quadratic_scales',
    'OrbitMass.height_order',
    'OrbitMass.height_josephus_order',
    'OrbitMass.cycle_record_product',
    'OrbitMass.overrun_border_law',
    'OrbitMass.unbounded_iff_one_copy',
    'OrbitMass.collatz_iff_path_cut',
    'OrbitMass.prefix_descent_sieve',
    'OrbitMass.next_complexity',
    'OrbitMass.avoiding_complexity_46407',
    'OrbitMass.height_of_sharp',
    'OrbitMass.height_of_log_gap',
    'OrbitMass.PrimitiveWindows.tight_bridge',
    'OrbitMass.PrimitiveWindows.first_mismatch_iff',
    'OrbitMass.PrimitiveWindows.first_mismatch_gap',
    'PairedDescent.parameters',
    'PairedDescent.many_pairs',
    'PairedResidues.exact19',
    'PairedResidues.counter128',
    'PairDrop.mismatch_drop_iff',
    'PairDrop.five_exceptions',
    'OffsetMerge.first_overlap',
    'OffsetMerge.unbounded_gap',
    'OrbitMass.MultiExit.Slope.classify',
    'OrbitMass.MultiExit.Slope.corrected_count',
    'OrbitMass.MultiExit.Slope.zero_short',
    'OrbitMass.MultiExit.Slope.one_extra',
    'OrbitMass.MultiExit.Slope.unique_extra',
    'OrbitMass.MultiExit.Slope.stopping5754',
    'PairedClassBridge.separate',
    'PairedClassBridge.zero_reduce',
    'PairedClassBridge.zero_iff',
    'PairedClassBridge.affine_class',
    'PairedClassBridge.odd_solution',
    'PairedClassBridge.position_class',
    'PairedClassBridge.unique_rep',
    'ChainReading.root_jnext',
    'ChainReading.root_spec',
    'ChainReading.next_total',
    'ChainReading.next_root',
    'ChainReading.recover',
    'ChainReading.next_unit',
    'ChainReading.next_iff_affine',
    'ChainReading.next_iff_predecessor',
    'ChainReading.predecessor_finset_card',
    'ChainReading.smaller_unit_next_iff',
    'ChainReading.double_next',
    'ChainReading.next_mod_not_deterministic',
    'ChainReading.unit_next_mod_not_deterministic',
    'ChainReading.finite_quotient_cannot_recognize_two',
    'ChainReading.finite_unit_quotient_step_injective',
    'ChainReading.finite_unit_quotient_collapses_basin',
    'ChainReading.next_preserves_eventual_two',
    'ChainReading.eventual_two_iff_all_finite_unit_quotients',
    'ChainReading.arbitrarily_long_increasing_unit_folded_prefix',
    'ChainReading.twice_odd_folded_prefix_divisibility',
    'ChainReading.twice_odd_folded_prefix_iff',
    'ChainReading.no_infinite_twice_odd_folded_template',
    'ChainReading.unit_branch_iff',
    'ChainReading.unit_branch_within_three',
    'ChainReading.NextN',
    'ChainReading.two_unit_predecessors_at_four',
    'ChainReading.reverse_level_exponential',
    'ChainReading.next_source_le_double',
    'ChainReading.nextN_source_le',
    'ChainReading.reverse_level_exponential_bounded',
    'ChainReading.next_target_multiple_three',
    'ChainReading.nextN_target_multiple_three',
    'ChainReading.next_from_multiple_three_enters_unit_iff',
    'ChainReading.nextN_multiple_three_iff_lt_factorization',
    'ChainReading.entry_predecessor_iff',
    'ChainReading.entry_ray_iff',
    'ChainReading.unit_predecessor_finset_card',
    'ChainReading.root_pair_predecessor_finset_card',
    'ChainReading.nextN_to_root_pair_iff',
    'ChainReading.first_root_pair_unique',
    'ChainReading.nextN_after_first_root_pair_iff',
    'ChainReading.outerRayEquiv',
    'ChainReading.graftedDecode',
    'ChainReading.graftedDecode_next_iff',
    'ChainReading.graftedDecode_nextN',
    'ChainReading.next_iff_exists_odd_count',
    'ChainReading.nextWithOddCount_iff_affine',
    'ChainReading.nextWithOddCount_eq_factorization',
    'ChainReading.same_odd_count_affine_difference',
    'ChainReading.same_odd_labels_difference',
    'ChainReading.same_odd_labels_start_gap',
    'ChainReading.same_infinite_odd_labels_start',
    'ChainReading.eventually_periodic_odd_labels_iff',
    'ChainReading.hasOddLabelWord_iff_modEq',
    'ChainReading.exists_hasOddLabelWord',
    'ChainReading.oddLabelWord_exact_class',
    'ChainReading.no_infinite_zero_odd_labels',
    'ChainReading.all_prefixes_iff_infinite_odd_labels',
    'ChainReading.leastOddPrefixStart_monotone',
    'ChainReading.leastOddPrefixStart_le_modulus',
    'ChainReading.leastOddPrefixStart_dvd_succ_sub',
    'ChainReading.oddPrefixCarry_spec',
    'ChainReading.infinite_odd_labels_iff_eventually_zero_carries',
    'ChainReading.infinite_odd_labels_iff_bounded_minima',
    'ChainReading.oddWordPath_closed_iff',
    'ChainReading.oddWordPath_iff_ray',
    'ChainReading.oddWordPath_translate',
    'ChainReading.oddPrefixCarry_iff_local',
    'ChainReading.oddWordPath_iff_affine',
    'ChainReading.oddWordPath_affine_without_even_target_counterexample',
    'ChainReading.oddWordPath_closed_unique',
    'ChainReading.oddWordCycleStart_eq_some',
    'ChainReading.oddLabelWordClock_eq_length_add_sum',
    'ChainReading.oddWordCycleStart_sum_lt_twice_length',
    'ChainReading.oddWordCycleStart_short_eq_two',
    'ChainReading.oddWordCycleStart_sum_lt_of_barrier',
    'ChainReading.oddWordCycleStart_six_eq_two',
    'ChainReading.nextN_exists_oddWordPath',
    'ChainReading.oddWordPath_nextN',
    'ChainReading.graftedSteps_closed_iff_cycle_word',
    'ChainReading.oddWordPath_append_iff',
    'ChainReading.oddWordCycleStart_rotate',
    'ChainReading.oddWordCycleStart_rotate_iff',
    'ChainReading.oddWordCycleStart_power_eq_some',
    'ChainReading.oddWordPath_repeat_displacement',
    'ChainReading.oddWordPath_repeat_dvd_first_displacement',
    'ChainReading.oddWordPath_repeat_first_gap',
    'ChainReading.oddWordPath_repeat_forever_closed',
    'ChainReading.graftedSteps_closed_short_eq_two',
    'ChainReading.graftedSteps_closed_six_eq_two',
    'ChainReading.oddWordCycleStart_seven_eq_two',
    'ChainReading.graftedSteps_closed_seven_eq_two',
    'ChainReading.oddWordPath_floor_gain',
    'ChainReading.oddWordCycleStart_sixteen_eq_two',
    'ChainReading.graftedSteps_closed_sixteen_eq_two',
    'ChainReading.foldPhaseValue_eq_citer',
    'ChainReading.foldPhaseValue_seam',
    'ChainReading.foldPhaseValue_covers_positive',
    'ChainReading.foldWorldStep_iff_read',
    'ChainReading.foldWorldEquivPositive',
    'ChainReading.foldWorld_has_nontrivial_seam',
    'ChainReading.firstSweepCount_eq',
    'ChainReading.firstSweepSurvivor_iff',
    'ChainReading.firstSweep_three_odd_clocks',
    'ChainReading.firstSweep_clock_parameter_rigid',
    'ChainReading.firstSweep_three_even_clock_mismatch',
    'ChainReading.foldPhase_firstSweep_three',
    'ChainReading.firstDeletionAfterWrap_iff',
    'ChainReading.firstDeletionAfterWrap_eq_of_same_remainder',
    'ChainReading.firstDeletionAfterWrap_distinct_same_odd_phase',
    'ChainReading.no_next_deletion_from_odd_phase_alone',
    'ChainReading.circleDelete_of_split',
    'ChainReading.circleDelete_map',
    'ChainReading.circleRun_map',
    'ChainReading.circleRun_partition',
    'ChainReading.circleRun_complete',
    'ChainReading.circleRun_sweep',
    'ChainReading.circleRun_firstSweep',
    'ChainReading.circleRun_firstSweep_victims',
    'ChainReading.circleRun_wrap_obstruction',
    'ChainReading.circleRun_firstSweep_by_rank',
    'ChainReading.circleRun_add',
    'ChainReading.circleRun_after_firstSweep',
    'ChainReading.equal_wrap_remainders_different_later_victims',
    'ChainReading.sweepResumeRanks_perm',
    'ChainReading.sweepResumeRanks_shorter',
    'ChainReading.firstSweepSeat_three_shift_two',
    'ChainReading.circleRun_alignedThree',
    'ChainReading.liftThreeRank_shift_two',
    'ChainReading.alignedThreeFuel_eq',
    'ChainReading.circleRun_alignedThree_at_rank',
    'ChainReading.circleRun_alignedThree_collatz_mem',
    'ChainReading.circleRun_alignedThree_collatz_at_rank',
    'ChainReading.circleRun_one_circle_reads_collatz',
    'ChainReading.circleRun_alignedThree_readout_counterexample',
    'ChainReading.threeSweepDecode_jnext',
    'ChainReading.undo_jiter',
    'ChainReading.threeSweepUnlift_next',
    'ChainReading.circleRun_adaptive_reads_collatz',
    'ChainReading.circleRun_adaptive_reads_collatz_explicit',
    'ChainReading.circleRun_135_reads_mixed_prefix',
    'ChainReading.circleClockTrace_spec',
    'ChainReading.circleClockTrace_mixed_example',
    'ChainReading.circleRun_alignedThree_prefix',
    'ChainReading.threeSweepPhaseBlock_jnext',
    'ChainReading.circleRun_horizon_prefix',
    'ChainReading.stableThreeSeat_realized',
    'ChainReading.stableThreeCursor_eq',
    'ChainReading.stableThreeBlock_eq',
    'ChainReading.stableThreeBlock_get',
    'ChainReading.stableThreeBlock_length',
    'ChainReading.stableThreeBlock_covers',
    'ChainReading.stableThreeBlock_realized',
    'ChainReading.circleRun_realizes_every_standard_time',
    'ChainReading.stableThreeBlock_example',
    'ChainReading.sweepResumeRanks_tailThree_map',
    'ChainReading.circleRun_tailThree_at_rank',
    'ChainReading.circleRun_tailThree_length',
    'ChainReading.circleRun_tailThree_realizes_block',
    'ChainReading.circleRun_tailThree_every_standard_time',
    'ChainReading.circleRun_tailThree_mixed_example',
    'ChainReading.tailThree_shift_rigid',
    'ChainReading.threeResidual_le',
    'ChainReading.threeResidual_next',
    'ChainReading.circleRun_residualThree_length',
    'ChainReading.circleRun_residualThree_at_rank',
    'ChainReading.circleRun_residualThree_block',
    'ChainReading.circleRun_residualThree_every_standard_time',
    'ChainReading.threeTailWord_add_bulk',
    'ChainReading.threeTailWord_surjective',
    'ChainReading.circleRun_residualThree_varying_example',
    'ChainReading.threeTailWord_eq_iff',
    'ChainReading.threeTailWord_existsUnique',
    'ChainReading.residualReadSeats_length',
    'ChainReading.residualReadStep_eq',
    'ChainReading.residualMinimumBulk_le_iff',
    'ChainReading.residualCircleRead_eq',
    'ChainReading.residualMinimumBulk_least',
    'ChainReading.residualMinimumBulk_varying_example',
    'ChainReading.threeResidual_mono',
    'ChainReading.residualMinimumBulk_mono',
    'ChainReading.residualCircleRead_all_wraps_iff',
    'ChainReading.threeTailWord_max_residual',
    'ChainReading.residualPredecessor_no_extra_branch',
    'ChainReading.residualPredecessor_iff',
    'ChainReading.residualPredecessor_has_two_iff',
    'ChainReading.residualPredecessor_full_branch_iff',
    'ChainReading.residualPredecessor_even_branch_exists',
    'ChainReading.residualPredecessor_mono',
    'ChainReading.residualPredecessor_finite_graph_iff',
    'ChainReading.residualGraphBulkNeed_le_iff',
    'ChainReading.residualPredecessor_requirement_iff',
    'ChainReading.residualPredecessor_finite_graph_at_bulk_iff',
    'ChainReading.residualPredecessor_finite_graph_least',
    'ChainReading.residualPredecessor_graph_capacity_example',
    'ChainReading.residualDenominator_ge_pow_two',
    'ChainReading.bounded_prefix_reads_at_bulk_one',
    'ChainReading.bounded_orbit_eventually_bulk_one',
    'ChainReading.selected_descent_has_josephus_readout',
    'ChainReading.selected_trigger_not_universal',
    'ChainReading.terminal_one_never_selected',
    'ChainReading.strict_drop_trigger_excludes_one',
    'ChainReading.terminal_one_11_13_endpoints',
    'ChainReading.selected_residues_mod_256',
    'ChainReading.selected_avoid_prefix',
    'ChainReading.selected_avoid_prefix_in_one_circle',
    'ChainReading.no_uniform_terminal_or_selected_horizon',
    'ChainReading.residualOrbitPath_in_one_circle',
    'ChainReading.residualOrbitPath_capacity_iff',
    'ChainReading.periodic_orbit_has_all_large_finite_circle_reads',
    'ChainReading.residualOrbitBulk_bounded_iff_two_exponential_bound',
    'ChainReading.residualOrbitBulk_universally_bounded',
    'ChainReading.residualOrbitBulk_uniform_explicit_bound',
    'ChainReading.residualPredecessor_capacity_example',
    'ChainReading.nextWithOddCount_citer',
    'ChainReading.nextWithOddCount_TcIter',
    'ChainReading.graftedNext_citer_exact',
    'ChainReading.graftedSteps_iff_exists_count',
    'ChainReading.graftedWordSteps_append_iff',
    'ChainReading.graftedInfiniteLabels_iff_zero_carries',
    'ChainReading.periodic_labels_realized_iff_stem_cycle',
    'ChainReading.oddWordSource_eq_some',
    'ChainReading.periodicLabelStart_eq_some',
    'ChainReading.oddWordSource_append',
    'ChainReading.periodicLabelStart_independent',
    'ChainReading.collatz_iff_zero_carries_eventually_one',
    'ChainReading.collatz_iff_grafted_infinite_labels_eventually_one',
    'ChainReading.grafted_reaches_two_iff_infinite_labels_eventually_one',
    'ChainReading.root_pair_escape_iff_prefix_gain_escapes',
    'ChainReading.avoids_one_iff_long_period_or_prefix_gain_escapes',
    'ChainReading.oddWordPath_two_iff_all_one',
    'ChainReading.periodic_grafted_tail_labels_all_one',
    'ChainReading.graftedWordSteps_iff_oddWordPath',
    'ChainReading.graftedCountedSteps_iff_exists_word',
    'ChainReading.graftedCountedSteps_clocks',
    'ChainReading.graftedCountedSteps_unique',
    'ChainReading.root_splice_iff',
    'ChainReading.rootPairEquiv',
    'ChainReading.rootPairEquiv_next_iff',
    'ChainReading.RootPairSteps',
    'ChainReading.rootPairEquiv_nextN',
    'ChainReading.root_pair_reverse_level_exponential',
    'ChainReading.root_path_iff',
    'ChainReading.root_bounded_iff_eventually_periodic',
    'ChainReading.root_pairs_escape_of_not_eventually_periodic',
    'ChainReading.collatz_iff_root_path_hits_one',
    'ChainReading.collatz_iff_grafted_reaches_two',
    'ChainReading.root_bounded_iff_odd_labels_periodic',
    'ChainReading.root_pairs_escape_of_aperiodic_odd_labels',
    'ChainReading.odd_labels_one_from_iff_vertex_two',
    'ChainReading.odd_labels_eventually_one_iff_hits_one',
    'ChainReading.collatz_iff_realized_odd_labels_eventually_one',
    'ChainReading.avoids_one_iff_long_period_or_root_escape',
    'ChainReading.folded_orbit_eventually_unit',
    'ChainReading.root_pair_escape_iff_aperiodic_labels',
    'ChainReading.avoids_one_iff_six_excluded_or_root_escape',
    'ChainReading.root_pair_escape_iff_standard_escape',
    'ChainReading.avoids_one_iff_long_period_or_standard_escape',
    'ChainReading.collatz_iff_excludes_root_obstructions',
    'ChainReading.nextWithOddCount_lt_of_le_one',
    'ChainReading.exists_vertex_two_of_odd_labels_eventually_le_one',
    'ChainReading.infinitely_often_odd_labels_ge_two_of_avoids_one',
    'ChainReading.oddWordPath_le_source_iff',
    'ChainReading.oddWordPath_le_barrier',
    'ChainReading.oddWordPath_varying_blocks_bounded',
    'ChainReading.oddWordOffset_le_den_add_gain',
    'ChainReading.oddWordPath_nondescending_source_bound',
    'ChainReading.odd_labels_periodic_of_bounded_affine_blocks',
    'ChainReading.odd_labels_periodic_iff_bounded_affine_blocks',
    'ChainReading.two_fold_edges_descend_above_sixteen',
    'ChainReading.two_fold_edges_descend_of_ne_two',
    'ChainReading.exists_vertex_two_of_two_fold_edge_budget',
    'ChainReading.two_fold_edge_budget_four_counterexample',
    'ChainReading.hits_one_of_two_fold_edge_budget',
    'ChainReading.four_fold_word_descend_of_ne_two',
    'ChainReading.foldBudgetCheck_descend',
    'ChainReading.five_fold_word_descend_of_ne_two',
    'ChainReading.four_fold_budget_six_not_two_fold_budget',
    'ChainReading.exists_vertex_two_of_four_fold_edge_budget',
    'ChainReading.oddLabelPrefix_window',
    'ChainReading.exists_vertex_two_of_foldBudgetCheck',
    'ChainReading.infinitely_often_exceeds_foldBudgetCheck',
    'ChainReading.exists_tail_minimum_exceeds_all_foldBudgets',
    'ChainReading.nextWithOddCount_countOdd',
    'ChainReading.oddWordPath_standard_counts',
    'ChainReading.state_bounded_iff_eventually_periodic',
    'ChainReading.standard_injective_of_aperiodic_odd_labels',
    'ChainReading.odd_label_prefix_gain_escapes',
    'ChainReading.odd_label_prefix_gain_escapes_iff',
    'OrbitMass.tail_window_compare',
    'ChainReading.odd_label_tail_window_compare',
    'ChainReading.oddWordGain_append',
    'ChainReading.oddWordDen_append',
    'ChainReading.oddWordOffset_append',
    'ChainReading.oddWordPath_short_nondescending_bound',
    'ChainReading.exists_tail_minimum_short_gain',
    'ChainReading.exists_tail_all_prefix_gain',
    'ChainReading.exists_tail_all_prefix_gain_and_rise',
    'ChainReading.odd_labels_periodic_iff_eventual_window_contraction',
    'ChainReading.odd_labels_periodic_iff_eventual_some_window',
    'ChainReading.oddLabelScaledHeight_add',
    'ChainReading.oddLabelScaledHeight_strictMono',
    'ChainReading.oddLabelScaledHeight_tendsto',
    'ChainReading.oddLabelScaledHeight_tendsto_atTop',
    'ChainReading.oddLabelScaledHeight_tendsto_iff',
    'ChainReading.oddLabelScaledHeight_succ',
    'ChainReading.oddLabelScaledHeight_eq_sum',
    'ChainReading.oddLabel_invGain_summable_iff',
    'ChainReading.exists_aperiodic_unrealizable_summable_labels',
    'ChainReading.exists_binary_aperiodic_unrealizable_labels',
    'ChainReading.constant_two_least_start',
    'ChainReading.constant_two_invGain_summable_not_realized',
    'ChainReading.odd_label_prefix_gain_tends_zero',
    'ChainReading.cover',
    'ChainReading.disperse',
    'ChainReading.disperse_closed',
    'ChainReading.disperse_even_roots',
    'ChainReading.cycle_bound',
    'BlockDescent.orbit7',
    'BlockDescent.orbit15',
    'BlockDescent.orbit219',
    'BlockDescent.orbit95',
    'BlockDescent.exact7',
    'BlockDescent.exact15',
    'BlockDescent.exact219',
    'BlockDescent.exact95',
    'BlockDescent.selected_drop',
    'BlockDescent.after_prefix',
    'BlockDescent.least_selected_visit_height',
    'BlockDescent.selectedBlock_isSome',
    'BlockDescent.selectedBlock_endpoint',
    'BlockDescent.least_selectedBlock_endpoint',
    'ChainReading.selectedBlock_exact_josephus_readout',
    'ChainReading.selectedBlock_budget_not_necessary',
    'ChainReading.stableThreeSeat_below_cutoff_iff',
    'ChainReading.first_standard_crossing_at_block_end',
    'ChainReading.aligned_circle_raw_seat_crossing',
    'ChainReading.least_counterexample_seat_barrier',
    'ChainReading.alignedCrossingSeats_card',
    'ChainReading.mem_alignedCrossingSeats_iff',
    'ChainReading.alignedCrossingSeats_card_stable',
    'ChainReading.stableThreeSeat_mem_alignedCrossingSeats_iff',
    'ChainReading.saturated_crossing_sets_can_be_avoided',
    'ChainReading.adaptiveOriginalSeat_eq',
    'ChainReading.adaptiveOriginalSeat_realized',
    'ChainReading.adaptiveOriginalSeat_odd_update',
    'ChainReading.adaptiveOriginalSeat_even_pair',
    'ChainReading.adaptiveOriginalSeat_rises_iff',
    'ChainReading.adaptiveOriginalSeat_ties_iff',
    'ChainReading.no_even_raw_seat_update',
    'ChainReading.adaptiveRawOrderClock_eq',
)


def audit_lines(source: str) -> dict[int, tuple[str, str]]:
    """限定审计文件只含导入、单行注释和成对的检查命令。"""
    commands = {}
    for line, text in enumerate(source.splitlines(), 1):
        text = text.strip()
        if not text or text.startswith('--') or re.fullmatch(r'import [\w.]+', text):
            continue
        match = re.fullmatch(r'(#check|#print axioms) ([\w.]+)', text)
        if not match:
            raise ValueError(f'Audit.lean:{line}: 无法识别的命令: {text}')
        commands[line] = (match[1], match[2])
    if not REQUIRED or len(REQUIRED) != len(set(REQUIRED)):
        raise ValueError('必查清单为空或有重复')
    expected = [(op, name) for name in REQUIRED for op in ('#check', '#print axioms')]
    if list(commands.values()) != expected:
        raise ValueError('Audit.lean 的声明、顺序或配对与 verify.py 必查清单不符')
    return commands


def check_axioms(name: str, text: str) -> None:
    if text == f"'{name}' does not depend on any axioms":
        return
    match = re.fullmatch(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\[\]]+)\]", text)
    if not match:
        raise ValueError(f'{name}: 公理报告名称或格式异常: {text}')
    deps = [part.strip() for part in match[1].split(',')]
    if len(deps) != len(set(deps)) or not set(deps) <= ALLOWED:
        raise ValueError(f'{name}: 公理重复或不在许可范围内: {deps}')


def write_log(stream: TextIO, text: str) -> None:
    """只转义日志中无法编码的字符，不修改 Lean 输出或调用方的流配置。"""
    try:
        stream.write(text)
    except UnicodeEncodeError:
        encoding = stream.encoding
        stream.write(text.encode(encoding, 'backslashreplace').decode(encoding))


def check(source: str, output: str) -> None:
    """用 Lean JSON 的源码行号配对，不能把空输出当成无公理。"""
    pending = audit_lines(source)
    for raw in output.splitlines():
        try:
            event = json.loads(raw)
        except json.JSONDecodeError as exc:
            raise ValueError(f'Lean 输出不是有效 JSON: {raw}') from exc
        if not isinstance(event, dict) or event.get('severity') != 'information':
            raise ValueError(f'意外的 Lean 诊断: {raw}')
        pos = event.get('pos')
        line = pos.get('line') if isinstance(pos, dict) else None
        if type(line) is not int or line not in pending:
            raise ValueError(f'额外、重复或无法定位的报告: {raw}')
        op, name = pending.pop(line)
        text = event.get('data')
        if not isinstance(text, str):
            raise ValueError(f'{name}: 报告缺少文本')
        if op == '#check':
            # Lean annotates universe-polymorphic names with .{u_1, u_2}.
            prefix = rf'{re.escape(name)}(?:\.\{{\w+(?:, \w+)*\}})? '
            if not re.match(prefix, text) or ':' not in text:
                raise ValueError(f'{name}: 类型报告不匹配: {text}')
        else:
            check_axioms(name, text)
        write_log(sys.stdout, text + '\n')
    if pending:
        raise ValueError(f'缺少 Lean 报告: {list(pending.values())}')


def main() -> None:
    source = (ROOT / 'Audit.lean').read_text(encoding='utf8')
    # 使用同一份源码快照，避免读取清单后再由 Lean 打开另一版文件。
    result = subprocess.run(['lake', 'env', 'lean', '--json', '--stdin'], cwd=ROOT,
                            input=source, stdout=subprocess.PIPE, encoding='utf8')
    if result.returncode:
        write_log(sys.stderr, result.stdout)
        result.check_returncode()
    check(source, result.stdout)
    write_log(sys.stdout, f'已逐名核对 {len(REQUIRED)} 份声明的类型输出及公理报告。请同时检查各声明的假设。\n')


if __name__ == '__main__':
    main()
