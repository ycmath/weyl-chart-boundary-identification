import WeylChart

open WeylChart

-- Module 1: WeylChart.PhasePolyChart
#print axioms pm1_xor
#print axioms pm1_sq
#print axioms pm1_inj
#print axioms bxor_comm
#print axioms bxor_assoc
#print axioms bxor_zero_left
#print axioms bxor_zero_right
#print axioms bxor_self
#print axioms bxor_cancel_left
#print axioms bxor_cancel_right
#print axioms bxor_eq_zero_iff
#print axioms bdot_symm
#print axioms bdot_zero_left
#print axioms bdot_zero_right
#print axioms bdot_xor_left
#print axioms bdot_xor_right
#print axioms sumBV_congr
#print axioms sumBV_const_zero
#print axioms sumBV_scale
#print axioms sumBV_add
#print axioms sumBV_comm
#print axioms sumBV_delta_all_q
#print axioms charSum_eq_all_q
#print axioms weylChart_id_all_q
#print axioms weylChart_pauli_basis_and_chirp_bridge_all_q
#print axioms weylChart_parseval_biorthog_all_q
#print axioms weylChart_phaseGate_right_all_q
#print axioms weylChart_word_terminal_all_q
#print axioms edroh_weylChart_defect_transport_all_q
#print axioms dense_matmul_false_con_witness

-- Module 2: WeylChart.ReedMullerPeeling
#print axioms bweight_bzero
#print axioms bweight_eq_zero_iff
#print axioms bweight_le_of_bsub
#print axioms moebius_xor_all_q
#print axioms moebius_const_false_all_q
#print axioms moebius_const_all_q
#print axioms moebius_subcube_congr_all_q
#print axioms moebius_involution_all_q
#print axioms rm_determined_by_low_weight_probes_all_q
#print axioms shift_rm_and_top_degree_all_q
#print axioms directional_derivative_degree_drop_all_q

-- Module 3: WeylChart.BoundaryIdentifiability
#print axioms bget_bzero_all_q
#print axioms bget_bxor_all_q
#print axioms bget_unitBV_all_q
#print axioms unitBV_ne_bzero_all_q
#print axioms bdot_unitBV_left_all_q
#print axioms bget_ext_all_q
#print axioms wordShift_from_boundary_probes_all_q
#print axioms finEq_eq_true_iff
#print axioms gf2Dot_congr
#print axioms gf2Dot_zero_left
#print axioms gf2Dot_zero_right
#print axioms gf2Dot_xor_left
#print axioms gf2Dot_xor_right
#print axioms gf2Dot_delta_left
#print axioms gf2Dot_scale_left
#print axioms gf2Dot_assoc
#print axioms incidence_invert_all_m
#print axioms evalWordShift_eq_incidence_all_q
#print axioms evalWordPhase_in_RM_all_q
#print axioms wordPhase_top_degree_linear_all_q
#print axioms zero_phase_words_force_zero_polys_all_q
#print axioms library_unique_of_invertible_B_all_q
#print axioms gauge_indistinguishable_of_singular_B_all_q
#print axioms binary_tree_hit_count_le_pow2
#print axioms binary_tree_query_lower_bound

-- Module 4: WeylChart.HadamardMixing
#print axioms weylChart_add_all_q
#print axioms matMulBV_add_right_all_q
#print axioms matMulBV_add_left_all_q
#print axioms phaseGateMat_mul_all_q
#print axioms hadamardWireMat_entries_all_q
#print axioms hadamard_square_eq_two_id_all_q
#print axioms weylChart_hadamard_right_all_q
#print axioms hadamardSandwich_eq_two_phaseGates_all_q
#print axioms weylChart_hadamard_sandwich_all_q
#print axioms hadamard_single_slice_blindness_all_q
#print axioms hadamard_doublet_complementary_and_extract_all_q
#print axioms hadamard_pauli_XZ_gauge_all_q
#print axioms hadamard_pauli_ZX_gauge_all_q
#print axioms hadamard_wire_free_gauge_all_q
#print axioms isRM_bget_all_q
#print axioms hadamard_sandwich_unique_with_anchor_all_q

-- Module 5: WeylChart.MultiHadamard
#print axioms weylChart_execMixedCircuit_eq_pathSum_all_q
#print axioms matMulBV_assoc_all_q
#print axioms phaseGateMat_orthog_all_q
#print axioms hadamardWireMat_symm_all_q
#print axioms execMixedCircuit_orthog_all_q
#print axioms weylChart_column_parseval_all_q
#print axioms weylChart_row_parseval_of_orthog_all_q
#print axioms weylChart_mixedCircuit_col_row_energy_all_q
#print axioms sumBV_translate_bxor_all_q
#print axioms walsh_autocorr_sq_all_h
#print axioms isRM1_eq_affine_all_h
#print axioms isRM2_polar_law_all_h
#print axioms quadratic_gauss_sq_rm2_all_h
#print axioms radical_obstruction_cancels_rm2_all_h
#print axioms symplectic_pair_elim_all_q
#print axioms triangle_radical_offset_witness
#print axioms ccz_hadamard3_weylChart_witness
#print axioms hadamard_support_phase_decoupling_all_q
#print axioms hadamard_sandwich_sharp_nonadaptive_unique_all_q
#print axioms hadamard_sandwich_sharp_adaptive_unique_all_q
#print axioms bv_pigeonhole_lt_all_dim
#print axioms disjoint_support_nonadaptive_lower_bound
#print axioms affine_product_ternary_lower_bound_all_dim
#print axioms hidden_spike_ternary_lower_bound_all_dim
#print axioms indexed_disjoint_support_nonadaptive_lower_bound_all_dim
#print axioms multislice_rm_spike_ternary_lower_bound_all_dim
#print axioms two_boundary_gauge_invariance_all_q
#print axioms two_hadamard_cz_nonlocal_gauge_all_q
