module

public import MillsMeasure

@[expose] public section


/-! Inspect the types and axiom lists of the public results. -/

-- Abel
#check MillsMeasure.jumps_mono
#print axioms MillsMeasure.jumps_mono
#check MillsMeasure.jumps_nonneg
#print axioms MillsMeasure.jumps_nonneg
#check MillsMeasure.abel_bound
#print axioms MillsMeasure.abel_bound
#check MillsMeasure.weighted_trivial
#print axioms MillsMeasure.weighted_trivial

-- Amplitude
#check MillsMeasure.eventually_R
#print axioms MillsMeasure.eventually_R
#check MillsMeasure.jac_anti
#print axioms MillsMeasure.jac_anti
#check MillsMeasure.opposite_variation
#print axioms MillsMeasure.opposite_variation
#check MillsMeasure.lower_scale
#print axioms MillsMeasure.lower_scale
#check MillsMeasure.amp_variation
#print axioms MillsMeasure.amp_variation

-- BlockSaving
#check MillsMeasure.row_saving
#print axioms MillsMeasure.row_saving
#check MillsMeasure.block_saving
#print axioms MillsMeasure.block_saving
#check MillsMeasure.bilinear_pad
#print axioms MillsMeasure.bilinear_pad
#check MillsMeasure.Phase.Middle.typeII
#print axioms MillsMeasure.Phase.Middle.typeII

-- Blocks
#check MillsMeasure.jump_interval
#print axioms MillsMeasure.jump_interval
#check MillsMeasure.product_jumps
#print axioms MillsMeasure.product_jumps
#check MillsMeasure.frozen_bound
#print axioms MillsMeasure.frozen_bound
#check MillsMeasure.one_block
#print axioms MillsMeasure.one_block
#check MillsMeasure.many_blocks
#print axioms MillsMeasure.many_blocks

-- Branching
#check MillsMeasure.err_nonneg
#print axioms MillsMeasure.err_nonneg
#check MillsMeasure.err_child
#print axioms MillsMeasure.err_child
#check MillsMeasure.child_count
#print axioms MillsMeasure.child_count
#check MillsMeasure.sum_child_weight
#print axioms MillsMeasure.sum_child_weight

-- Centered
#check MillsMeasure.Phase.shift_error
#print axioms MillsMeasure.Phase.shift_error
#check MillsMeasure.Phase.low_power
#print axioms MillsMeasure.Phase.low_power
#check MillsMeasure.Phase.centered_limit
#print axioms MillsMeasure.Phase.centered_limit
#check MillsMeasure.Phase.shifted_limit
#print axioms MillsMeasure.Phase.shifted_limit

-- Clipping
#check MillsMeasure.step_loss
#print axioms MillsMeasure.step_loss
#check MillsMeasure.hit_gap_budget
#print axioms MillsMeasure.hit_gap_budget
#check MillsMeasure.small_factor
#print axioms MillsMeasure.small_factor
#check MillsMeasure.Regular.child_width_step
#print axioms MillsMeasure.Regular.child_width_step
#check MillsMeasure.Regular.child_inflation
#print axioms MillsMeasure.Regular.child_inflation
#check MillsMeasure.Regular.part_near_child
#print axioms MillsMeasure.Regular.part_near_child

-- Correlation
#check MillsMeasure.reciprocal_sqrt_sum
#print axioms MillsMeasure.reciprocal_sqrt_sum
#check MillsMeasure.correlation_row
#print axioms MillsMeasure.correlation_row
#check MillsMeasure.complex_square_add
#print axioms MillsMeasure.complex_square_add
#check MillsMeasure.cross_bound
#print axioms MillsMeasure.cross_bound
#check MillsMeasure.block_energy
#print axioms MillsMeasure.block_energy

-- CostError
#check MillsMeasure.rho_tendsto
#print axioms MillsMeasure.rho_tendsto
#check MillsMeasure.log_R_variation
#print axioms MillsMeasure.log_R_variation
#check MillsMeasure.width_log_bounds
#print axioms MillsMeasure.width_log_bounds
#check MillsMeasure.cost_error
#print axioms MillsMeasure.cost_error

-- Curvature
#check MillsMeasure.Rising.mono
#print axioms MillsMeasure.Rising.mono
#check MillsMeasure.exceptional_count
#print axioms MillsMeasure.exceptional_count
#check MillsMeasure.sum_wave_trivial
#print axioms MillsMeasure.sum_wave_trivial
#check MillsMeasure.weighted_band
#print axioms MillsMeasure.weighted_band
#check MillsMeasure.central_band
#print axioms MillsMeasure.central_band
#check MillsMeasure.floor_band
#print axioms MillsMeasure.floor_band
#check MillsMeasure.weighted_curvature_sum
#print axioms MillsMeasure.weighted_curvature_sum
#check MillsMeasure.curvature_sum
#print axioms MillsMeasure.curvature_sum

-- Cylinder
#check MillsMeasure.edge_pos
#print axioms MillsMeasure.edge_pos
#check MillsMeasure.edge_anti
#print axioms MillsMeasure.edge_anti
#check MillsMeasure.width_pos
#print axioms MillsMeasure.width_pos
#check MillsMeasure.edge_cube
#print axioms MillsMeasure.edge_cube
#check MillsMeasure.child_subset
#print axioms MillsMeasure.child_subset
#check MillsMeasure.deriv_edge
#print axioms MillsMeasure.deriv_edge
#check MillsMeasure.width_bounds
#print axioms MillsMeasure.width_bounds
#check MillsMeasure.parent_child_width
#print axioms MillsMeasure.parent_child_width

-- CylinderMass
#check MillsMeasure.label_ge_first
#print axioms MillsMeasure.label_ge_first
#check MillsMeasure.label_scale
#print axioms MillsMeasure.label_scale
#check MillsMeasure.label_domain
#print axioms MillsMeasure.label_domain
#check MillsMeasure.actual_label
#print axioms MillsMeasure.actual_label
#check MillsMeasure.log_label_tendsto
#print axioms MillsMeasure.log_label_tendsto
#check MillsMeasure.Regular.cell_cost_ratio
#print axioms MillsMeasure.Regular.cell_cost_ratio
#check MillsMeasure.Regular.cylinderBound
#print axioms MillsMeasure.Regular.cylinderBound

-- Decay
#check MillsMeasure.decay_of_blocks
#print axioms MillsMeasure.decay_of_blocks
#check MillsMeasure.block_ratio
#print axioms MillsMeasure.block_ratio

-- Density
#check MillsMeasure.measurable_band
#print axioms MillsMeasure.measurable_band
#check MillsMeasure.stage_ae
#print axioms MillsMeasure.stage_ae
#check MillsMeasure.stage_cell
#print axioms MillsMeasure.stage_cell
#check MillsMeasure.background_eval
#print axioms MillsMeasure.background_eval
#check MillsMeasure.physical_length
#print axioms MillsMeasure.physical_length
#check MillsMeasure.density_domain
#print axioms MillsMeasure.density_domain
#check MillsMeasure.stageDensity_bounds
#print axioms MillsMeasure.stageDensity_bounds
#check MillsMeasure.background_bounds
#print axioms MillsMeasure.background_bounds
#check MillsMeasure.background_finite
#print axioms MillsMeasure.background_finite

-- DerivativeTest
#check MillsMeasure.real_increment
#print axioms MillsMeasure.real_increment
#check MillsMeasure.diff_eq_deriv
#print axioms MillsMeasure.diff_eq_deriv
#check MillsMeasure.rising_of_deriv
#print axioms MillsMeasure.rising_of_deriv
#check MillsMeasure.wave_neg
#print axioms MillsMeasure.wave_neg
#check MillsMeasure.second_derivative_test
#print axioms MillsMeasure.second_derivative_test

-- Difference
#check MillsMeasure.sample_continuous
#print axioms MillsMeasure.sample_continuous
#check MillsMeasure.mark_child
#print axioms MillsMeasure.mark_child
#check MillsMeasure.unit_difference
#print axioms MillsMeasure.unit_difference
#check MillsMeasure.block_difference
#print axioms MillsMeasure.block_difference
#check MillsMeasure.sample_prefix
#print axioms MillsMeasure.sample_prefix

-- Dimension
#check MillsMeasure.normalize_decay
#print axioms MillsMeasure.normalize_decay
#check MillsMeasure.sums_subset
#print axioms MillsMeasure.sums_subset
#check MillsMeasure.compact_part
#print axioms MillsMeasure.compact_part
#check MillsMeasure.dimension_of_section_decay
#print axioms MillsMeasure.dimension_of_section_decay
#check MillsMeasure.interval_of_section_decay
#print axioms MillsMeasure.interval_of_section_decay

-- Discrepancy
#check MillsMeasure.log_shift
#print axioms MillsMeasure.log_shift
#check MillsMeasure.higher_powers
#print axioms MillsMeasure.higher_powers
#check MillsMeasure.shift_total
#print axioms MillsMeasure.shift_total
#check MillsMeasure.psi_segment
#print axioms MillsMeasure.psi_segment
#check MillsMeasure.psi_discrepancy
#print axioms MillsMeasure.psi_discrepancy

-- DivisorBound
#check MillsMeasure.divisor_bound
#print axioms MillsMeasure.divisor_bound
#check MillsMeasure.bilinear_coeff_bound
#print axioms MillsMeasure.bilinear_coeff_bound

-- Endpoint
#check MillsMeasure.schoenfeld_of_RH
#print axioms MillsMeasure.schoenfeld_of_RH

-- Exact
#check MillsMeasure.nested
#print axioms MillsMeasure.nested
#check MillsMeasure.prefix_label
#print axioms MillsMeasure.prefix_label
#check MillsMeasure.label_mem
#print axioms MillsMeasure.label_mem
#check MillsMeasure.prefix_inside
#print axioms MillsMeasure.prefix_inside
#check MillsMeasure.exact_gauge_of_input
#print axioms MillsMeasure.exact_gauge_of_input
#check MillsMeasure.first_exact_of_input
#print axioms MillsMeasure.first_exact_of_input
#check MillsMeasure.node_exact_of_input
#print axioms MillsMeasure.node_exact_of_input
#check MillsMeasure.exact_prefix_of_input
#print axioms MillsMeasure.exact_prefix_of_input

-- Existence
#check MillsMeasure.W₃_nonempty
#print axioms MillsMeasure.W₃_nonempty
#check MillsMeasure.K_nonempty
#print axioms MillsMeasure.K_nonempty
#check MillsMeasure.shift_mem
#print axioms MillsMeasure.shift_mem
#check MillsMeasure.zero_mem_closure_K
#print axioms MillsMeasure.zero_mem_closure_K
#check MillsMeasure.not_isClosed_K
#print axioms MillsMeasure.not_isClosed_K

-- Exponents
#check MillsMeasure.typeI_savings
#print axioms MillsMeasure.typeI_savings
#check MillsMeasure.typeII_savings
#print axioms MillsMeasure.typeII_savings
#check MillsMeasure.dyadic_margin
#print axioms MillsMeasure.dyadic_margin
#check MillsMeasure.margin_38_terms
#print axioms MillsMeasure.margin_38_terms

-- Extension
#check MillsMeasure.parent_le
#print axioms MillsMeasure.parent_le
#check MillsMeasure.parent_mono
#print axioms MillsMeasure.parent_mono
#check MillsMeasure.parent_label
#print axioms MillsMeasure.parent_label
#check MillsMeasure.Admissible.starts
#print axioms MillsMeasure.Admissible.starts
#check MillsMeasure.Starts.admissible
#print axioms MillsMeasure.Starts.admissible
#check MillsMeasure.Starts.full
#print axioms MillsMeasure.Starts.full
#check MillsMeasure.previous_test
#print axioms MillsMeasure.previous_test
#check MillsMeasure.Regular.new_test
#print axioms MillsMeasure.Regular.new_test
#check MillsMeasure.parent_scale
#print axioms MillsMeasure.parent_scale

-- FD2
#check MillsMeasure.eventually_middle_real
#print axioms MillsMeasure.eventually_middle_real
#check MillsMeasure.real_mangoldt
#print axioms MillsMeasure.real_mangoldt
#check MillsMeasure.eventually_middle
#print axioms MillsMeasure.eventually_middle
#check MillsMeasure.dyadic_mangoldt
#print axioms MillsMeasure.dyadic_mangoldt

-- Fourier
#check MillsMeasure.fill_head
#print axioms MillsMeasure.fill_head
#check MillsMeasure.reverse_weight
#print axioms MillsMeasure.reverse_weight
#check MillsMeasure.change_relation
#print axioms MillsMeasure.change_relation
#check MillsMeasure.decay_of_input
#print axioms MillsMeasure.decay_of_input
#check MillsMeasure.dimension_of_input
#print axioms MillsMeasure.dimension_of_input
#check MillsMeasure.section_average
#print axioms MillsMeasure.section_average
#check MillsMeasure.section_cube
#print axioms MillsMeasure.section_cube
#check MillsMeasure.intervals_of_input
#print axioms MillsMeasure.intervals_of_input

-- FourierAverage
#check MillsMeasure.fourier_average
#print axioms MillsMeasure.fourier_average
#check MillsMeasure.Decay.integrable_cube
#print axioms MillsMeasure.Decay.integrable_cube

-- FourierStages
#check MillsMeasure.transform_limit_of_input
#print axioms MillsMeasure.transform_limit_of_input
#check MillsMeasure.dyadic_measurable
#print axioms MillsMeasure.dyadic_measurable
#check MillsMeasure.dyadic_disjoint
#print axioms MillsMeasure.dyadic_disjoint
#check MillsMeasure.power_label
#print axioms MillsMeasure.power_label
#check MillsMeasure.dyadic_cover
#print axioms MillsMeasure.dyadic_cover
#check MillsMeasure.dyadic_stage_sum
#print axioms MillsMeasure.dyadic_stage_sum
#check MillsMeasure.dyadic_difference_sum
#print axioms MillsMeasure.dyadic_difference_sum
#check MillsMeasure.decay_of_stage_estimates
#print axioms MillsMeasure.decay_of_stage_estimates

-- Gaps
#check MillsMeasure.step_pos
#print axioms MillsMeasure.step_pos
#check MillsMeasure.step_small
#print axioms MillsMeasure.step_small
#check MillsMeasure.step_lower
#print axioms MillsMeasure.step_lower
#check MillsMeasure.hit_child
#print axioms MillsMeasure.hit_child
#check MillsMeasure.hit_mono
#print axioms MillsMeasure.hit_mono
#check MillsMeasure.edge_drop
#print axioms MillsMeasure.edge_drop
#check MillsMeasure.hit_diameter
#print axioms MillsMeasure.hit_diameter
#check MillsMeasure.child_gap
#print axioms MillsMeasure.child_gap
#check MillsMeasure.clip_nonneg
#print axioms MillsMeasure.clip_nonneg
#check MillsMeasure.clip_sum
#print axioms MillsMeasure.clip_sum

-- Gauge
#check MillsMeasure.R_pos
#print axioms MillsMeasure.R_pos
#check MillsMeasure.gauge_zero
#print axioms MillsMeasure.gauge_zero
#check MillsMeasure.gauge_pos
#print axioms MillsMeasure.gauge_pos
#check MillsMeasure.log_R
#print axioms MillsMeasure.log_R
#check MillsMeasure.gauge_triple
#print axioms MillsMeasure.gauge_triple
#check MillsMeasure.R_iterate
#print axioms MillsMeasure.R_iterate
#check MillsMeasure.gauge_mono
#print axioms MillsMeasure.gauge_mono
#check MillsMeasure.gauge_tendsto_zero
#print axioms MillsMeasure.gauge_tendsto_zero

-- GaugeMeasure
#check MillsMeasure.cost_zero
#print axioms MillsMeasure.cost_zero
#check MillsMeasure.cost_cylinder
#print axioms MillsMeasure.cost_cylinder
#check MillsMeasure.extension_independent
#print axioms MillsMeasure.extension_independent
#check MillsMeasure.SharpBound.le
#print axioms MillsMeasure.SharpBound.le
#check MillsMeasure.identify_of_covers
#print axioms MillsMeasure.identify_of_covers

-- Global
#check MillsMeasure.first_label_unique
#print axioms MillsMeasure.first_label_unique
#check MillsMeasure.firstSection_compact
#print axioms MillsMeasure.firstSection_compact
#check MillsMeasure.firstSection_disjoint
#print axioms MillsMeasure.firstSection_disjoint
#check MillsMeasure.firstSection_union
#print axioms MillsMeasure.firstSection_union
#check MillsMeasure.split_levelCost
#print axioms MillsMeasure.split_levelCost
#check MillsMeasure.global_identification
#print axioms MillsMeasure.global_identification

-- Grid
#check MillsMeasure.grid_swap
#print axioms MillsMeasure.grid_swap
#check MillsMeasure.grid_eq
#print axioms MillsMeasure.grid_eq
#check MillsMeasure.dyadic_grid
#print axioms MillsMeasure.dyadic_grid
#check MillsMeasure.dyadic_double
#print axioms MillsMeasure.dyadic_double

-- High
#check MillsMeasure.Compatible.step
#print axioms MillsMeasure.Compatible.step
#check MillsMeasure.Compatible.ratio
#print axioms MillsMeasure.Compatible.ratio
#check MillsMeasure.Compatible.lower
#print axioms MillsMeasure.Compatible.lower
#check MillsMeasure.upper_argument
#print axioms MillsMeasure.upper_argument
#check MillsMeasure.unit_size
#print axioms MillsMeasure.unit_size
#check MillsMeasure.block_estimates
#print axioms MillsMeasure.block_estimates

-- Identification
#check MillsMeasure.label_prime
#print axioms MillsMeasure.label_prime
#check MillsMeasure.cells_cover
#print axioms MillsMeasure.cells_cover
#check MillsMeasure.cells_disjoint
#print axioms MillsMeasure.cells_disjoint
#check MillsMeasure.cell_mesh
#print axioms MillsMeasure.cell_mesh
#check MillsMeasure.mesh_tendsto
#print axioms MillsMeasure.mesh_tendsto
#check MillsMeasure.levelCost_limit
#print axioms MillsMeasure.levelCost_limit
#check MillsMeasure.section_identification
#print axioms MillsMeasure.section_identification

-- Initial
#check MillsMeasure.uniform_block
#print axioms MillsMeasure.uniform_block
#check MillsMeasure.uniform_change
#print axioms MillsMeasure.uniform_change
#check MillsMeasure.first_tail
#print axioms MillsMeasure.first_tail
#check MillsMeasure.initial_tail
#print axioms MillsMeasure.initial_tail

-- Inversion
#check MillsMeasure.transform_charFun
#print axioms MillsMeasure.transform_charFun
#check MillsMeasure.continuous_transform
#print axioms MillsMeasure.continuous_transform
#check MillsMeasure.integrate_test
#print axioms MillsMeasure.integrate_test
#check MillsMeasure.interval_of_integrable_transform
#print axioms MillsMeasure.interval_of_integrable_transform

-- Limits
#check MillsMeasure.err_tendsto
#print axioms MillsMeasure.err_tendsto
#check MillsMeasure.Regular.cell_upper
#print axioms MillsMeasure.Regular.cell_upper
#check MillsMeasure.Regular.branch_sum_cells
#print axioms MillsMeasure.Regular.branch_sum_cells
#check MillsMeasure.Regular.branch_limit
#print axioms MillsMeasure.Regular.branch_limit
#check MillsMeasure.Regular.path_limit
#print axioms MillsMeasure.Regular.path_limit
#check MillsMeasure.Regular.path_mass
#print axioms MillsMeasure.Regular.path_mass
#check MillsMeasure.Regular.hausdorff_le_path
#print axioms MillsMeasure.Regular.hausdorff_le_path

-- LocalCount
#check MillsMeasure.loss_pos
#print axioms MillsMeasure.loss_pos
#check MillsMeasure.loss_small
#print axioms MillsMeasure.loss_small
#check MillsMeasure.local_count
#print axioms MillsMeasure.local_count
#check MillsMeasure.sieve_count
#print axioms MillsMeasure.sieve_count

-- LocalMass
#check MillsMeasure.inflation_pos
#print axioms MillsMeasure.inflation_pos
#check MillsMeasure.inflation_tendsto
#print axioms MillsMeasure.inflation_tendsto
#check MillsMeasure.large_eventually
#print axioms MillsMeasure.large_eventually
#check MillsMeasure.hit_subset
#print axioms MillsMeasure.hit_subset
#check MillsMeasure.Regular.part_sum
#print axioms MillsMeasure.Regular.part_sum
#check MillsMeasure.Regular.part_clipped
#print axioms MillsMeasure.Regular.part_clipped
#check MillsMeasure.Regular.part_le
#print axioms MillsMeasure.Regular.part_le
#check MillsMeasure.Regular.child_part
#print axioms MillsMeasure.Regular.child_part
#check MillsMeasure.Regular.part_count
#print axioms MillsMeasure.Regular.part_count
#check MillsMeasure.Regular.part_density
#print axioms MillsMeasure.Regular.part_density

-- LongGrid
#check MillsMeasure.cut_bound
#print axioms MillsMeasure.cut_bound
#check MillsMeasure.rescale_grid
#print axioms MillsMeasure.rescale_grid
#check MillsMeasure.grid_witness
#print axioms MillsMeasure.grid_witness
#check MillsMeasure.Phase.Middle.rectangle
#print axioms MillsMeasure.Phase.Middle.rectangle
#check MillsMeasure.Phase.Middle.long_sum
#print axioms MillsMeasure.Phase.Middle.long_sum

-- Low
#check MillsMeasure.wave_lipschitz
#print axioms MillsMeasure.wave_lipschitz
#check MillsMeasure.Phase.Positive.dx_bound
#print axioms MillsMeasure.Phase.Positive.dx_bound
#check MillsMeasure.Phase.Positive.variation
#print axioms MillsMeasure.Phase.Positive.variation
#check MillsMeasure.Phase.low
#print axioms MillsMeasure.Phase.low
#check MillsMeasure.Phase.Middle.unweighted
#print axioms MillsMeasure.Phase.Middle.unweighted

-- MainResults
#check MillsMeasure.schoenfeld
#print axioms MillsMeasure.schoenfeld
#check MillsMeasure.endpoint_estimate
#print axioms MillsMeasure.endpoint_estimate
#check MillsMeasure.exact_gauge
#print axioms MillsMeasure.exact_gauge
#check MillsMeasure.exact_prefix
#print axioms MillsMeasure.exact_prefix
#check MillsMeasure.stage_isFinite
#print axioms MillsMeasure.stage_isFinite
#check MillsMeasure.weak_convergence
#print axioms MillsMeasure.weak_convergence
#check MillsMeasure.transform_limit
#print axioms MillsMeasure.transform_limit
#check MillsMeasure.fourier_decay
#print axioms MillsMeasure.fourier_decay
#check MillsMeasure.decay_K
#print axioms MillsMeasure.decay_K
#check MillsMeasure.decay_prefix
#print axioms MillsMeasure.decay_prefix
#check MillsMeasure.fourier_dimension
#print axioms MillsMeasure.fourier_dimension
#check MillsMeasure.sumset_interval
#print axioms MillsMeasure.sumset_interval

-- Majorant
#check MillsMeasure.labels_finite
#print axioms MillsMeasure.labels_finite
#check MillsMeasure.first_cost_lt_top
#print axioms MillsMeasure.first_cost_lt_top
#check MillsMeasure.total_bound
#print axioms MillsMeasure.total_bound
#check MillsMeasure.Regular.levelCost_tail
#print axioms MillsMeasure.Regular.levelCost_tail
#check MillsMeasure.Regular.first_majorant
#print axioms MillsMeasure.Regular.first_majorant
#check MillsMeasure.Regular.majorant
#print axioms MillsMeasure.Regular.majorant
#check MillsMeasure.Regular.hausdorff_lt_top
#print axioms MillsMeasure.Regular.hausdorff_lt_top
#check MillsMeasure.Regular.identify_of_sharp
#print axioms MillsMeasure.Regular.identify_of_sharp

-- Mangoldt
#check MillsMeasure.vaughan_sum
#print axioms MillsMeasure.vaughan_sum
#check MillsMeasure.Phase.Middle.cutoff
#print axioms MillsMeasure.Phase.Middle.cutoff
#check MillsMeasure.Phase.Middle.weighted_mangoldt
#print axioms MillsMeasure.Phase.Middle.weighted_mangoldt

-- Moderate
#check MillsMeasure.scale_or_zero
#print axioms MillsMeasure.scale_or_zero
#check MillsMeasure.moderate
#print axioms MillsMeasure.moderate

-- Original
#check MillsMeasure.image_gauge_le
#print axioms MillsMeasure.image_gauge_le
#check MillsMeasure.prefix_image
#print axioms MillsMeasure.prefix_image
#check MillsMeasure.compare_original
#print axioms MillsMeasure.compare_original

-- Oscillation
#check MillsMeasure.norm_wave
#print axioms MillsMeasure.norm_wave
#check MillsMeasure.wave_add
#print axioms MillsMeasure.wave_add
#check MillsMeasure.wave_int
#print axioms MillsMeasure.wave_int
#check MillsMeasure.wave_sub_int
#print axioms MillsMeasure.wave_sub_int
#check MillsMeasure.inverseStep_mul
#print axioms MillsMeasure.inverseStep_mul
#check MillsMeasure.slopeFactor_mono
#print axioms MillsMeasure.slopeFactor_mono
#check MillsMeasure.band_sin
#print axioms MillsMeasure.band_sin
#check MillsMeasure.inverseStep_norm
#print axioms MillsMeasure.inverseStep_norm
#check MillsMeasure.inverseStep_dist
#print axioms MillsMeasure.inverseStep_dist
#check MillsMeasure.wave_step
#print axioms MillsMeasure.wave_step
#check MillsMeasure.increasing_band
#print axioms MillsMeasure.increasing_band

-- Parts
#check MillsMeasure.wave_deriv
#print axioms MillsMeasure.wave_deriv
#check MillsMeasure.decreasing_parts
#print axioms MillsMeasure.decreasing_parts

-- PathMass
#check MillsMeasure.regular_exists
#print axioms MillsMeasure.regular_exists
#check MillsMeasure.Regular.large
#print axioms MillsMeasure.Regular.large
#check MillsMeasure.Regular.next
#print axioms MillsMeasure.Regular.next
#check MillsMeasure.Regular.contracts
#print axioms MillsMeasure.Regular.contracts
#check MillsMeasure.Regular.sandwich
#print axioms MillsMeasure.Regular.sandwich
#check MillsMeasure.Regular.envelopes
#print axioms MillsMeasure.Regular.envelopes
#check MillsMeasure.Regular.truncated
#print axioms MillsMeasure.Regular.truncated
#check MillsMeasure.Regular.mass_bounds
#print axioms MillsMeasure.Regular.mass_bounds
#check MillsMeasure.Regular.mass_pos
#print axioms MillsMeasure.Regular.mass_pos
#check MillsMeasure.Regular.upper_tendsto
#print axioms MillsMeasure.Regular.upper_tendsto
#check MillsMeasure.Regular.conserve
#print axioms MillsMeasure.Regular.conserve
#check MillsMeasure.Regular.envelope_gap
#print axioms MillsMeasure.Regular.envelope_gap
#check MillsMeasure.Regular.raw_tendsto
#print axioms MillsMeasure.Regular.raw_tendsto
#check MillsMeasure.child_gt
#print axioms MillsMeasure.child_gt
#check MillsMeasure.Regular.pathMass_eq
#print axioms MillsMeasure.Regular.pathMass_eq
#check MillsMeasure.Regular.pathMass_tendsto
#print axioms MillsMeasure.Regular.pathMass_tendsto
#check MillsMeasure.Regular.pathMass_conserve
#print axioms MillsMeasure.Regular.pathMass_conserve
#check MillsMeasure.Regular.pathMass_nonneg
#print axioms MillsMeasure.Regular.pathMass_nonneg

-- Paths
#check MillsMeasure.exponent_pos
#print axioms MillsMeasure.exponent_pos
#check MillsMeasure.mem_cylinder_iff
#print axioms MillsMeasure.mem_cylinder_iff
#check MillsMeasure.exclude_endpoint
#print axioms MillsMeasure.exclude_endpoint
#check MillsMeasure.compact_base
#print axioms MillsMeasure.compact_base
#check MillsMeasure.compact_section
#print axioms MillsMeasure.compact_section
#check MillsMeasure.compact_cylinder
#print axioms MillsMeasure.compact_cylinder
#check MillsMeasure.measurable_K
#print axioms MillsMeasure.measurable_K

-- Phase
#check MillsMeasure.Phase.deriv_value
#print axioms MillsMeasure.Phase.deriv_value
#check MillsMeasure.Phase.deriv_dx
#print axioms MillsMeasure.Phase.deriv_dx
#check MillsMeasure.Phase.deriv_yx
#print axioms MillsMeasure.Phase.deriv_yx
#check MillsMeasure.Phase.deriv_yxx
#print axioms MillsMeasure.Phase.deriv_yxx
#check MillsMeasure.Phase.scaled
#print axioms MillsMeasure.Phase.scaled

-- PowerSaving
#check MillsMeasure.Phase.Middle.zpos
#print axioms MillsMeasure.Phase.Middle.zpos
#check MillsMeasure.Phase.Middle.zone
#print axioms MillsMeasure.Phase.Middle.zone
#check MillsMeasure.Phase.Middle.typeI
#print axioms MillsMeasure.Phase.Middle.typeI

-- PrimeEstimates
#check MillsMeasure.theta_error
#print axioms MillsMeasure.theta_error
#check MillsMeasure.theta_interval
#print axioms MillsMeasure.theta_interval
#check MillsMeasure.log_weight_bounds
#print axioms MillsMeasure.log_weight_bounds
#check MillsMeasure.prime_count_bounds
#print axioms MillsMeasure.prime_count_bounds

-- Proposition
#check MillsMeasure.crop_window
#print axioms MillsMeasure.crop_window
#check MillsMeasure.cropped_sum
#print axioms MillsMeasure.cropped_sum
#check MillsMeasure.proposition_4_1
#print axioms MillsMeasure.proposition_4_1
#check MillsMeasure.few_changes
#print axioms MillsMeasure.few_changes

-- Rates
#check MillsMeasure.slack_bounds
#print axioms MillsMeasure.slack_bounds
#check MillsMeasure.scaled_transition
#print axioms MillsMeasure.scaled_transition
#check MillsMeasure.eventual_R_double
#print axioms MillsMeasure.eventual_R_double
#check MillsMeasure.change_high
#print axioms MillsMeasure.change_high
#check MillsMeasure.change_tail
#print axioms MillsMeasure.change_tail

-- Realization
#check MillsMeasure.label_step
#print axioms MillsMeasure.label_step
#check MillsMeasure.label_large
#print axioms MillsMeasure.label_large
#check MillsMeasure.cylinder_disjoint
#print axioms MillsMeasure.cylinder_disjoint
#check MillsMeasure.Regular.node_univ
#print axioms MillsMeasure.Regular.node_univ
#check MillsMeasure.Regular.node_apply
#print axioms MillsMeasure.Regular.node_apply
#check MillsMeasure.Regular.node_ae
#print axioms MillsMeasure.Regular.node_ae
#check MillsMeasure.Regular.node_restrict
#print axioms MillsMeasure.Regular.node_restrict
#check MillsMeasure.Regular.node_iterate
#print axioms MillsMeasure.Regular.node_iterate
#check MillsMeasure.Regular.node_tail
#print axioms MillsMeasure.Regular.node_tail
#check MillsMeasure.Regular.node_root_ae
#print axioms MillsMeasure.Regular.node_root_ae
#check MillsMeasure.Regular.node_cell
#print axioms MillsMeasure.Regular.node_cell
#check MillsMeasure.Regular.node_cell_mass
#print axioms MillsMeasure.Regular.node_cell_mass
#check MillsMeasure.Regular.node_pos
#print axioms MillsMeasure.Regular.node_pos

-- Regimes
#check MillsMeasure.hit_pos
#print axioms MillsMeasure.hit_pos
#check MillsMeasure.parent_error
#print axioms MillsMeasure.parent_error
#check MillsMeasure.Regular.part_mid
#print axioms MillsMeasure.Regular.part_mid
#check MillsMeasure.Regular.part_coarse
#print axioms MillsMeasure.Regular.part_coarse
#check MillsMeasure.Regular.two_hits
#print axioms MillsMeasure.Regular.two_hits

-- Rounding
#check MillsMeasure.Phase.Middle.room
#print axioms MillsMeasure.Phase.Middle.room
#check MillsMeasure.Phase.Middle.candidates
#print axioms MillsMeasure.Phase.Middle.candidates
#check MillsMeasure.Phase.Middle.length
#print axioms MillsMeasure.Phase.Middle.length

-- ScaledPhase
#check MillsMeasure.Phase.Valid.size_pos
#print axioms MillsMeasure.Phase.Valid.size_pos
#check MillsMeasure.Phase.Valid.size_compare
#print axioms MillsMeasure.Phase.Valid.size_compare
#check MillsMeasure.Phase.Valid.shifted
#print axioms MillsMeasure.Phase.Valid.shifted
#check MillsMeasure.Phase.Valid.ratios
#print axioms MillsMeasure.Phase.Valid.ratios
#check MillsMeasure.Phase.Valid.product_bounds
#print axioms MillsMeasure.Phase.Valid.product_bounds

-- Scales
#check MillsMeasure.cutoff_tendsto
#print axioms MillsMeasure.cutoff_tendsto
#check MillsMeasure.near_R
#print axioms MillsMeasure.near_R
#check MillsMeasure.mid_R_eventually
#print axioms MillsMeasure.mid_R_eventually
#check MillsMeasure.scale_relation
#print axioms MillsMeasure.scale_relation

-- Sharp
#check MillsMeasure.Regular.one_hit
#print axioms MillsMeasure.Regular.one_hit
#check MillsMeasure.Regular.small_nodes
#print axioms MillsMeasure.Regular.small_nodes
#check MillsMeasure.Regular.large_interval
#print axioms MillsMeasure.Regular.large_interval
#check MillsMeasure.Regular.all_intervals
#print axioms MillsMeasure.Regular.all_intervals
#check MillsMeasure.Regular.sharp
#print axioms MillsMeasure.Regular.sharp

-- Shift
#check MillsMeasure.Phase.Box.rate_pos
#print axioms MillsMeasure.Phase.Box.rate_pos
#check MillsMeasure.Phase.Box.domain
#print axioms MillsMeasure.Phase.Box.domain
#check MillsMeasure.Phase.Box.mixed
#print axioms MillsMeasure.Phase.Box.mixed
#check MillsMeasure.Phase.Box.diff_bounds
#print axioms MillsMeasure.Phase.Box.diff_bounds

-- ShortGrid
#check MillsMeasure.log_smooth
#print axioms MillsMeasure.log_smooth
#check MillsMeasure.zeta_smooth
#print axioms MillsMeasure.zeta_smooth
#check MillsMeasure.harmonic_grid
#print axioms MillsMeasure.harmonic_grid
#check MillsMeasure.Phase.Middle.short_row
#print axioms MillsMeasure.Phase.Middle.short_row
#check MillsMeasure.Phase.Middle.short_sum
#print axioms MillsMeasure.Phase.Middle.short_sum

-- Slope
#check MillsMeasure.slopeR_deriv
#print axioms MillsMeasure.slopeR_deriv
#check MillsMeasure.slopeR_nonneg
#print axioms MillsMeasure.slopeR_nonneg
#check MillsMeasure.R_increasing
#print axioms MillsMeasure.R_increasing
#check MillsMeasure.slopeDensity_deriv
#print axioms MillsMeasure.slopeDensity_deriv
#check MillsMeasure.unit_parts
#print axioms MillsMeasure.unit_parts

-- StageBounds
#check MillsMeasure.admissible_K
#print axioms MillsMeasure.admissible_K
#check MillsMeasure.Admissible.subset
#print axioms MillsMeasure.Admissible.subset
#check MillsMeasure.Admissible.measurableSet
#print axioms MillsMeasure.Admissible.measurableSet
#check MillsMeasure.Admissible.full_cells
#print axioms MillsMeasure.Admissible.full_cells
#check MillsMeasure.to_K_label
#print axioms MillsMeasure.to_K_label
#check MillsMeasure.stage_comparison
#print axioms MillsMeasure.stage_comparison
#check MillsMeasure.stage_finite
#print axioms MillsMeasure.stage_finite
#check MillsMeasure.Admissible.stage_ratio
#print axioms MillsMeasure.Admissible.stage_ratio

-- StageGrid
#check MillsMeasure.label_band
#print axioms MillsMeasure.label_band
#check MillsMeasure.cell_label
#print axioms MillsMeasure.cell_label
#check MillsMeasure.step_self
#print axioms MillsMeasure.step_self
#check MillsMeasure.step_previous
#print axioms MillsMeasure.step_previous
#check MillsMeasure.stage_unit
#print axioms MillsMeasure.stage_unit
#check MillsMeasure.band_grid
#print axioms MillsMeasure.band_grid
#check MillsMeasure.block_grid
#print axioms MillsMeasure.block_grid

-- Statements
#check MillsMeasure.paperCost_eq
#print axioms MillsMeasure.paperCost_eq
#check MillsMeasure.paperMeasure_eq
#print axioms MillsMeasure.paperMeasure_eq
#check MillsMeasure.paper_levelCost
#print axioms MillsMeasure.paper_levelCost
#check MillsMeasure.theorem_1_1
#print axioms MillsMeasure.theorem_1_1
#check MillsMeasure.original_section
#print axioms MillsMeasure.original_section
#check MillsMeasure.theorem_1_2
#print axioms MillsMeasure.theorem_1_2
#check MillsMeasure.sum_representation
#print axioms MillsMeasure.sum_representation
#check MillsMeasure.corollary_1_3
#print axioms MillsMeasure.corollary_1_3

-- Subpower
#check MillsMeasure.eventually_log_power
#print axioms MillsMeasure.eventually_log_power
#check MillsMeasure.all_divisors
#print axioms MillsMeasure.all_divisors
#check MillsMeasure.loss_bound
#print axioms MillsMeasure.loss_bound
#check MillsMeasure.root_power
#print axioms MillsMeasure.root_power

-- Substitution
#check MillsMeasure.char_wave
#print axioms MillsMeasure.char_wave
#check MillsMeasure.density_measurable
#print axioms MillsMeasure.density_measurable
#check MillsMeasure.density_nonneg
#print axioms MillsMeasure.density_nonneg
#check MillsMeasure.unit_interval
#print axioms MillsMeasure.unit_interval
#check MillsMeasure.density_at_edge
#print axioms MillsMeasure.density_at_edge
#check MillsMeasure.substitute_edge
#print axioms MillsMeasure.substitute_edge
#check MillsMeasure.unit_substitution
#print axioms MillsMeasure.unit_substitution
#check MillsMeasure.amp_next
#print axioms MillsMeasure.amp_next

-- Sumset
#check MillsMeasure.compact_sums
#print axioms MillsMeasure.compact_sums
#check MillsMeasure.exists_convolution
#print axioms MillsMeasure.exists_convolution
#check MillsMeasure.Decay.integrable_pow
#print axioms MillsMeasure.Decay.integrable_pow
#check MillsMeasure.interval_of_decay
#print axioms MillsMeasure.interval_of_decay
#check MillsMeasure.section_interval
#print axioms MillsMeasure.section_interval

-- Threshold
#check MillsMeasure.block_neg
#print axioms MillsMeasure.block_neg
#check MillsMeasure.change_abs
#print axioms MillsMeasure.change_abs
#check MillsMeasure.transition
#print axioms MillsMeasure.transition
#check MillsMeasure.threshold_one
#print axioms MillsMeasure.threshold_one
#check MillsMeasure.frequency_iff
#print axioms MillsMeasure.frequency_iff
#check MillsMeasure.threshold_bound
#print axioms MillsMeasure.threshold_bound

-- TreeMeasure
#check MillsMeasure.exp_succ
#print axioms MillsMeasure.exp_succ
#check MillsMeasure.exp_ge_one
#print axioms MillsMeasure.exp_ge_one
#check MillsMeasure.child_frame
#print axioms MillsMeasure.child_frame
#check MillsMeasure.frame_subset
#print axioms MillsMeasure.frame_subset
#check MillsMeasure.eval_sum
#print axioms MillsMeasure.eval_sum
#check MillsMeasure.atoms_outside
#print axioms MillsMeasure.atoms_outside
#check MillsMeasure.Regular.nodeMass_conserve
#print axioms MillsMeasure.Regular.nodeMass_conserve
#check MillsMeasure.Regular.atoms_mass
#print axioms MillsMeasure.Regular.atoms_mass
#check MillsMeasure.Regular.tree_limit
#print axioms MillsMeasure.Regular.tree_limit
#check MillsMeasure.Regular.tree_conserve
#print axioms MillsMeasure.Regular.tree_conserve

-- TypeI
#check MillsMeasure.Phase.Valid.fixed_bounds
#print axioms MillsMeasure.Phase.Valid.fixed_bounds
#check MillsMeasure.Phase.Valid.fixed_test
#print axioms MillsMeasure.Phase.Valid.fixed_test
#check MillsMeasure.Phase.Valid.small_derivative
#print axioms MillsMeasure.Phase.Valid.small_derivative
#check MillsMeasure.Phase.Valid.large_derivative
#print axioms MillsMeasure.Phase.Valid.large_derivative

-- TypeII
#check MillsMeasure.scaled_second
#print axioms MillsMeasure.scaled_second
#check MillsMeasure.Phase.Box.pair
#print axioms MillsMeasure.Phase.Box.pair
#check MillsMeasure.Phase.Box.typeII
#print axioms MillsMeasure.Phase.Box.typeII

-- Vaughan
#check MillsMeasure.short_of_lt
#print axioms MillsMeasure.short_of_lt
#check MillsMeasure.long_of_le
#print axioms MillsMeasure.long_of_le
#check MillsMeasure.short_product
#print axioms MillsMeasure.short_product
#check MillsMeasure.long_zeta_zero
#print axioms MillsMeasure.long_zeta_zero
#check MillsMeasure.vaughan
#print axioms MillsMeasure.vaughan
#check MillsMeasure.vaughan_apply
#print axioms MillsMeasure.vaughan_apply
#check MillsMeasure.short_mu_bound
#print axioms MillsMeasure.short_mu_bound
#check MillsMeasure.long_mu_bound
#print axioms MillsMeasure.long_mu_bound
#check MillsMeasure.short_mangoldt_bound
#print axioms MillsMeasure.short_mangoldt_bound
#check MillsMeasure.long_mangoldt_bound
#print axioms MillsMeasure.long_mangoldt_bound
#check MillsMeasure.short_coeff_bound
#print axioms MillsMeasure.short_coeff_bound

-- Weak
#check MillsMeasure.band_integral
#print axioms MillsMeasure.band_integral
#check MillsMeasure.band_mass
#print axioms MillsMeasure.band_mass
#check MillsMeasure.band_compare
#print axioms MillsMeasure.band_compare
#check MillsMeasure.cell_in_unit
#print axioms MillsMeasure.cell_in_unit
#check MillsMeasure.cell_oscillation
#print axioms MillsMeasure.cell_oscillation
#check MillsMeasure.Admissible.ae_band
#print axioms MillsMeasure.Admissible.ae_band
#check MillsMeasure.Admissible.stage_tendsto
#print axioms MillsMeasure.Admissible.stage_tendsto
#check MillsMeasure.weak_of_input
#print axioms MillsMeasure.weak_of_input

-- Weight
#check MillsMeasure.mem_children
#print axioms MillsMeasure.mem_children
#check MillsMeasure.weight_pos
#print axioms MillsMeasure.weight_pos
#check MillsMeasure.R_mono
#print axioms MillsMeasure.R_mono
#check MillsMeasure.R_log_le
#print axioms MillsMeasure.R_log_le
#check MillsMeasure.child_weight_bounds
#print axioms MillsMeasure.child_weight_bounds

-- Window
#check MillsMeasure.norm_mark
#print axioms MillsMeasure.norm_mark
#check MillsMeasure.mark_eq_zero
#print axioms MillsMeasure.mark_eq_zero
#check MillsMeasure.jumps_product
#print axioms MillsMeasure.jumps_product
#check MillsMeasure.jumps_pane
#print axioms MillsMeasure.jumps_pane
#check MillsMeasure.test_jumps
#print axioms MillsMeasure.test_jumps
#check MillsMeasure.test_window
#print axioms MillsMeasure.test_window

-- Require the sharpest stated range, including the case of exactly three
-- summands in the set itself.
example {S : Set ℝ} (h : MillsMeasure.Admissible S) :
    ∃ a b : ℝ, a < b ∧ ∀ x ∈ Set.Ioo a b, ∃ y : Fin 3 → ℝ,
      (∀ i, y i ∈ S) ∧ ∑ i, y i = x :=
  (MillsMeasure.corollary_1_3 h).2 3 le_rfl
