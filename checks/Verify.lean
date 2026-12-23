module

import MillsMeasure

/-! Inspect the hypotheses together with the axioms. -/
open MillsMeasure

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
#check MillsMeasure.width_bounds
#print axioms MillsMeasure.width_bounds
#check MillsMeasure.parent_child_width
#print axioms MillsMeasure.parent_child_width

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

-- PrimeEstimates
#check MillsMeasure.theta_error
#print axioms MillsMeasure.theta_error
#check MillsMeasure.theta_interval
#print axioms MillsMeasure.theta_interval
#check MillsMeasure.log_weight_bounds
#print axioms MillsMeasure.log_weight_bounds
#check MillsMeasure.prime_count_bounds
#print axioms MillsMeasure.prime_count_bounds

-- Exponents
#check MillsMeasure.typeI_savings
#print axioms MillsMeasure.typeI_savings
#check MillsMeasure.typeII_savings
#print axioms MillsMeasure.typeII_savings
#check MillsMeasure.dyadic_margin
#print axioms MillsMeasure.dyadic_margin
#check MillsMeasure.margin_38_terms
#print axioms MillsMeasure.margin_38_terms

-- Decay
#check MillsMeasure.decay_of_blocks
#print axioms MillsMeasure.decay_of_blocks
#check MillsMeasure.block_ratio
#print axioms MillsMeasure.block_ratio

-- Inversion
#check MillsMeasure.transform_charFun
#print axioms MillsMeasure.transform_charFun
#check MillsMeasure.continuous_transform
#print axioms MillsMeasure.continuous_transform
#check MillsMeasure.integrate_test
#print axioms MillsMeasure.integrate_test
#check MillsMeasure.interval_of_integrable_transform
#print axioms MillsMeasure.interval_of_integrable_transform

-- Sumset
#check MillsMeasure.compact_sums
#print axioms MillsMeasure.compact_sums
#check MillsMeasure.exists_convolution
#print axioms MillsMeasure.exists_convolution
#check MillsMeasure.Decay.integrable_pow
#print axioms MillsMeasure.Decay.integrable_pow
#check MillsMeasure.interval_of_decay
#print axioms MillsMeasure.interval_of_decay
#check MillsMeasure.interval_39
#print axioms MillsMeasure.interval_39
#check MillsMeasure.interval_38
#print axioms MillsMeasure.interval_38
#check MillsMeasure.threshold_38
#print axioms MillsMeasure.threshold_38
#check MillsMeasure.section_interval
#print axioms MillsMeasure.section_interval
#check MillsMeasure.section_interval_38
#print axioms MillsMeasure.section_interval_38
