# Result index

Each declaration advertised in the README, the formalization report, the changelog and the classical-theory
coverage, with the narrowest supported module that exposes it. Supported modules are the documented non-`Aux`
modules: `import` that module (or `import BGW` where the last column says so) to use the declaration.
Modules whose name contains `Aux` are internal and may change in any release.

Opt-in areas, not imported by `BGW`: `BGW.Laminations`, `BGW.Multitype`, `BGW.RandomGrowth`, `BGW.Spine` and
`BGW.Looptrees` (for example `import BGW.Spine.VertexMarks`). A module marked *opt-in closure* below imports one
of them.

## `BGW.BranchingRandomWalk`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.BranchingRandomWalk.additiveMartingale_eq_unit` | `BGW.BranchingRandomWalk.AdditiveMartingale` | yes |
| `BGW.BranchingRandomWalk.belowFiltration` | `BGW.BranchingRandomWalk.AdditiveMartingale` | yes |
| `BGW.BranchingRandomWalk.integrable_additiveMartingale` | `BGW.BranchingRandomWalk.AdditiveMartingale` | yes |
| `BGW.BranchingRandomWalk.integral_additiveMartingale_eq_one` | `BGW.BranchingRandomWalk.AdditiveMartingale` | yes |
| `BGW.BranchingRandomWalk.martingale_additiveMartingale` | `BGW.BranchingRandomWalk.AdditiveMartingale` | yes |
| `BGW.BranchingRandomWalk.ChaseEscapeStatus.I` | `BGW.BranchingRandomWalk.ChaseEscapeCTMC` | no |
| `BGW.BranchingRandomWalk.ChaseEscapeStatus.S` | `BGW.BranchingRandomWalk.ChaseEscapeCTMC` | no |
| `BGW.BranchingRandomWalk.LhutOcc.Q` | `BGW.BranchingRandomWalk.LaplaceReverseExitLhut` | no |

## `BGW.Combinatorics`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Combinatorics.Dissection.ExplorationPosition.L` | `BGW.Combinatorics.Dissection.Exploration` | no |

## `BGW.ContinuumTrees`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Probability.BridgeConvergence.bulkMovingBridge_tendsto` | `BGW.ContinuumTrees.BridgeConvergence.BulkGaussian` | yes |
| `BGW.Probability.BridgeConvergence.bulkMovingBridge_tendsto_movingVariance` | `BGW.ContinuumTrees.BridgeConvergence.BulkGaussian` | yes |
| `BGW.Probability.BridgeConvergence.largeEndpointWeightedBridge_tendsto` | `BGW.ContinuumTrees.BridgeConvergence.LargeEndpointWeights` | yes |
| `BGW.Probability.BridgeConvergence.largeEndpointWeightedSquaredIncrementSum_tendsto` | `BGW.ContinuumTrees.BridgeConvergence.LargeEndpointWeights` | yes |
| `BGW.Probability.BridgeConvergence.smallEndpointMovingBridge_tendsto` | `BGW.ContinuumTrees.BridgeConvergence.SmallEndpointBridge` | no |
| `BGW.Probability.BridgeConvergence.eventually_smallEndpoint_normalizer_pos` | `BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares` | yes |
| `BGW.Probability.BridgeConvergence.exists_smallEndpoint_matchingTilt` | `BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares` | yes |
| `BGW.Probability.BridgeConvergence.smallEndpointSquaredIncrementSum_tendsto` | `BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares` | yes |
| `BGW.Probability.BridgeConvergence.smallEndpointWeightedSquaredIncrementSum_tendsto` | `BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares` | yes |
| `BGW.ContinuumTrees.BrownianBridge.law` | `BGW.ContinuumTrees.BrownianBridge` | yes |
| `BGW.ContinuumTrees.BrownianD.bridgeD` | `BGW.ContinuumTrees.BrownianD` | yes |
| `BGW.ContinuumTrees.BrownianD.map_eval_bridgeD` | `BGW.ContinuumTrees.BrownianD` | yes |
| `BGW.ContinuumTrees.BrownianD.map_restrict_bridgeD_absolutelyContinuous` | `BGW.ContinuumTrees.BrownianD` | yes |
| `BGW.ContinuumTrees.BrownianD.map_restrict_bridgeD_eq_withDensity` | `BGW.ContinuumTrees.BrownianD` | yes |
| `BGW.ContinuumTrees.BrownianD.wienerD` | `BGW.ContinuumTrees.BrownianD` | yes |
| `BGW.ContinuumTrees.Coding.ghDist_le_two_mul_norm` | `BGW.ContinuumTrees.CodingGH` | yes |
| `BGW.ContinuumTrees.Coding.lipschitzWith_two_toGHSpace` | `BGW.ContinuumTrees.CodingGH` | yes |
| `BGW.MetricMeasure.RootedMeasuredGHSpace.lipschitzWith_underlyingGH_forgetRoot` | `BGW.ContinuumTrees.CodingGH` | yes |
| `BGW.ContinuumTrees.Coding.underlyingGH_forgetRoot_rootedMeasuredGHSpace` | `BGW.ContinuumTrees.CodingGHCompat` | yes |
| `BGW.ContinuumTrees.Coding.mass` | `BGW.ContinuumTrees.CodingMeasure` | yes |
| `BGW.ContinuumTrees.Coding.root` | `BGW.ContinuumTrees.CodingMeasure` | yes |
| `BGW.ContinuumTrees.Coding.rootedCompactMeasuredSpace` | `BGW.ContinuumTrees.CodingMeasure` | yes |
| `BGW.ContinuumTrees.Coding.fourPoint` | `BGW.ContinuumTrees.CodingRealTree` | yes |
| `BGW.ContinuumTrees.Coding.hasMidpoints` | `BGW.ContinuumTrees.CodingRealTree` | yes |
| `BGW.ContinuumTrees.Coding.isRealTree` | `BGW.ContinuumTrees.CodingRealTree` | yes |
| `BGW.ContinuumTrees.Coding.lipschitzWith_rootedMeasuredGHSpace` | `BGW.ContinuumTrees.CodingStability` | yes |
| `BGW.ContinuumTrees.FiniteTree.remarkDivisor` | `BGW.ContinuumTrees.ContourAdapters` | yes |
| `BGW.ContinuumTrees.FiniteTree.remarkDivisor_pos` | `BGW.ContinuumTrees.ContourAdapters` | yes |
| `BGW.ContinuumTrees.FiniteTree.tendsto_map_contour_of_tendsto_map_paperContour` | `BGW.ContinuumTrees.ContourAdapters` | yes |
| `BGW.ContinuumTrees.FiniteTree.tendsto_map_paperContour_of_tendsto_map_contour` | `BGW.ContinuumTrees.ContourAdapters` | yes |
| `BGW.ContinuumTrees.FiniteTree.tendsto_real_size_lt_of_ratio` | `BGW.ContinuumTrees.ContourAdapters` | yes |
| `BGW.ContinuumTrees.FiniteTree.tendsto_remarkDivisor_atTop` | `BGW.ContinuumTrees.ContourAdapters` | yes |
| `BGW.PlaneTree.abs_paperTimeChange_sub_le` | `BGW.ContinuumTrees.ContourAdapters` | yes |
| `BGW.PlaneTree.paperContourFunction` | `BGW.ContinuumTrees.ContourAdapters` | yes |
| `BGW.PlaneTree.paperTimeChange` | `BGW.ContinuumTrees.ContourAdapters` | yes |
| `BGW.ContinuumTrees.FiniteTree.contourFunction_vertexTime` | `BGW.ContinuumTrees.ContourEmbedding` | yes |
| `BGW.ContinuumTrees.FiniteTree.isometry_vertexEmbedding` | `BGW.ContinuumTrees.ContourEmbedding` | yes |
| `BGW.ContinuumTrees.FiniteTree.vertexEmbedding` | `BGW.ContinuumTrees.ContourEmbedding` | yes |
| `BGW.ContinuumTrees.FiniteTree.tendsto_rooted_laws_of_contour` | `BGW.ContinuumTrees.ContourLawConvergence` | yes |
| `BGW.ContinuumTrees.FiniteTree.tendsto_rooted_laws_of_paperContour_remarkDivisor` | `BGW.ContinuumTrees.ContourPaperTransfer` | yes |
| `BGW.ContinuumTrees.Coding.dimH_univ_le_of_holder` | `BGW.ContinuumTrees.Dimension` | yes |
| `BGW.ContinuumTrees.Coding.holderWith_projection` | `BGW.ContinuumTrees.Dimension` | yes |
| `BGW.StableTrees.Excursion` | `BGW.ContinuumTrees.ExcursionCarrier` | yes |
| `BGW.StableTrees.Excursion.lifetime` | `BGW.ContinuumTrees.ExcursionCarrier` | yes |
| `BGW.StableTrees.Excursion.lifetime_pos` | `BGW.ContinuumTrees.ExcursionCarrier` | yes |
| `BGW.StableTrees.excursionScale` | `BGW.ContinuumTrees.ExcursionCarrier` | yes |
| `BGW.StableTrees.normalizeExc` | `BGW.ContinuumTrees.ExcursionCarrier` | yes |
| `BGW.ContinuumTrees.LeafMeasure.tendsto_rooted_leaf_laws_of_contour` | `BGW.ContinuumTrees.LeafLawConvergence` | yes |
| `BGW.ContinuumTrees.LeafMeasure.tendsto_rooted_leaf_laws_of_contour_of_top` | `BGW.ContinuumTrees.LeafLawConvergence` | yes |
| `BGW.ContinuumTrees.LeafMeasure.dist_scale_leaf_vertex_le` | `BGW.ContinuumTrees.LeafLawConvergenceDeterministic` | yes |
| `BGW.ContinuumTrees.LeafMeasure.leafIndex_numLeaves_sub_one` | `BGW.ContinuumTrees.LeafLawConvergenceDeterministic` | yes |
| `BGW.ContinuumTrees.LeafMeasure.leafRootedCompactMeasuredSpace` | `BGW.ContinuumTrees.LeafLawConvergenceDeterministic` | yes |
| `BGW.ContinuumTrees.LeafMeasure.abs_idxTime_leaf_sub_vertex_le` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.idxTime` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.leafIndex` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.leafMass` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.leafTimeMeasure` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.levyProkhorovDist_map_projection_le_of_coupling` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.levyProkhorovDist_mass_leafMass_le` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.levyProkhorovDist_vertex_leaf_le` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.map_leafRank_volume` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.map_rank_volume` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.numLeaves` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.rank` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.tendsto_levyProkhorovDist_vertex_leaf` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.tendsto_levyProkhorovDist_vertex_leaf_of_tendsto` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.LeafMeasure.vertexTimeMeasure` | `BGW.ContinuumTrees.LeafMeasure` | yes |
| `BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge` | `BGW.ContinuumTrees.StandardBrownianExcursion` | yes |
| `BGW.ContinuumTrees.StandardBrownianExcursion.treeLaw_eq_vervaatBridge` | `BGW.ContinuumTrees.StandardBrownianExcursion` | yes |
| `BGW.ContinuumTrees.FiniteTree.map_sampleVertex_volume` | `BGW.ContinuumTrees.UniformVertexSampling` | yes |
| `BGW.ContinuumTrees.VervaatBridge.law` | `BGW.ContinuumTrees.VervaatBridge` | yes |

## `BGW.Fragmentation`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Fragmentation.IsBrownianCutRainSource` | `BGW.Fragmentation.BrownianCutDistanceLaw` | no |
| `BGW.Fragmentation.brownianCutTree_hasLaw_standard` | `BGW.Fragmentation.BrownianCutTree` | no |

## `BGW.GeneratingFunction`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.eq_one_of_offspringGF_eq` | `BGW.GeneratingFunction` | yes |
| `BGW.exists_lt_one_offspringGF_le` | `BGW.GeneratingFunction` | yes |
| `BGW.offspringGF_mono` | `BGW.GeneratingFunction` | yes |
| `BGW.offspringGF_one` | `BGW.GeneratingFunction` | yes |
| `BGW.offspringGF_zero` | `BGW.GeneratingFunction` | yes |
| `BGW.tsum_measure_singleton` | `BGW.GeneratingFunction` | yes |

## `BGW.Geometry`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Geometry.Dimension.dimH_le_of_covering_liminf_ne_top` | `BGW.Geometry.Dimension.CoveringBounds` | yes |
| `BGW.Geometry.Dimension.dimH_le_of_finite_covering_liminf_ne_top` | `BGW.Geometry.Dimension.CoveringBounds` | yes |
| `BGW.Geometry.Dimension.dimH_le_of_hasCoveringExponent` | `BGW.Geometry.Dimension.CoveringExponent` | yes |
| `BGW.Geometry.Dimension.dimH_pair_via_coveringExponent` | `BGW.Geometry.Dimension.CoveringExponent` | yes |
| `BGW.Geometry.Dimension.dimH_Icc` | `BGW.Geometry.Dimension.HausdorffBounds` | yes |
| `BGW.Geometry.Dimension.dimH_univ_eq_of_dist_comparison_surjective` | `BGW.Geometry.Dimension.HausdorffBounds` | yes |
| `BGW.Geometry.Dimension.dimH_univ_le_inv_of_unitInterval_holder_surjective` | `BGW.Geometry.Dimension.HausdorffBounds` | yes |
| `BGW.Geometry.Dimension.exists_pos_measure_stratum_restrict_le_ediam_rpow` | `BGW.Geometry.Dimension.LocalMassDistribution` | yes |
| `BGW.Geometry.Dimension.le_dimH_of_ae_small_closedBall_mass_bound` | `BGW.Geometry.Dimension.LocalMassDistribution` | yes |
| `BGW.Geometry.Dimension.le_dimH_of_measure_le_hausdorff` | `BGW.Geometry.Dimension.MassDistribution` | yes |
| `BGW.Geometry.Dimension.le_dimH_of_small_ediam_mass_bound` | `BGW.Geometry.Dimension.MassDistribution` | yes |

## `BGW.Laminations`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Laminations.IsGeodesicLamination` | `BGW.Laminations.Basic` (opt-in closure) | no |
| `BGW.Laminations.codedCompactsOfRelation` | `BGW.Laminations.Basic` (opt-in closure) | no |
| `BGW.Laminations.isClosed_isGeodesicLamination` | `BGW.Laminations.Basic` (opt-in closure) | no |
| `BGW.Laminations.isGeodesicLamination_codedCompactsOfRelation` | `BGW.Laminations.Basic` (opt-in closure) | no |
| `BGW.Laminations.continuousCompacts` | `BGW.Laminations.Continuous` (opt-in closure) | no |
| `BGW.Laminations.isGeodesicLamination_continuousCompacts` | `BGW.Laminations.Continuous` (opt-in closure) | no |
| `BGW.Laminations.ApproximatesRelation` | `BGW.Laminations.Convergence` (opt-in closure) | no |
| `BGW.Laminations.limitRelation` | `BGW.Laminations.Convergence` (opt-in closure) | no |
| `BGW.Laminations.tendsto_codedCompactsOfRelation` | `BGW.Laminations.Convergence` (opt-in closure) | no |
| `BGW.Laminations.tendsto_codedCompactsOfRelation_of_maximal` | `BGW.Laminations.Convergence` (opt-in closure) | no |
| `BGW.Laminations.finiteCompacts` | `BGW.Laminations.Finite` (opt-in closure) | no |
| `BGW.Laminations.isGeodesicLamination_finiteCompacts` | `BGW.Laminations.Finite` (opt-in closure) | no |

## `BGW.LocallyFinite`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.LocallyFinite.bienaymeLaw_finiteVertices` | `BGW.LocallyFinite.Atoms` | yes |
| `BGW.LocallyFinite.bienaymeLaw_restrict_finiteVertices` | `BGW.LocallyFinite.Atoms` | yes |
| `BGW.LocallyFinite.bienaymeLaw_toLocallyFinite` | `BGW.LocallyFinite.Atoms` | yes |
| `BGW.LocallyFinite.measurableEmbedding_toLocallyFinite` | `BGW.LocallyFinite.Atoms` | yes |
| `BGW.LocallyFinite.measurableSet_finiteVertices` | `BGW.LocallyFinite.Atoms` | yes |
| `BGW.LocallyFinite.tsum_weight_le_one` | `BGW.LocallyFinite.Atoms` | yes |
| `BGW.LocallyFinite.Tree` | `BGW.LocallyFinite.Basic` | yes |
| `BGW.LocallyFinite.IsBienayme` | `BGW.LocallyFinite.Branching` | yes |
| `BGW.LocallyFinite.bienaymeLaw_childrenEvent` | `BGW.LocallyFinite.Branching` | yes |
| `BGW.LocallyFinite.childrenEvent` | `BGW.LocallyFinite.Branching` | yes |
| `BGW.LocallyFinite.isBienayme_bienaymeLaw` | `BGW.LocallyFinite.Branching` | yes |
| `BGW.cond_pi_countBridges_apply_eq_tsum` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.cond_pi_countBridges_singleton` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.cond_pi_countBridges_singleton_shift` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.countsOfWord` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.countsOfWord_stepWord` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.isProbabilityMeasure_cond_pi_countBridges` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.pi_countBridges_ne_zero_iff` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.stepWord_countsOfWord` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.tsum_bridgeWords_walkWeight_mul` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.tsum_shift_weight_mul` | `BGW.LocallyFinite.BridgeLaw` | yes |
| `BGW.LocallyFinite.bridge_degree_permutation_event` | `BGW.LocallyFinite.BridgeStatistics` | yes |
| `BGW.LocallyFinite.conditioned_bridge_rotation_invariant_event` | `BGW.LocallyFinite.BridgeStatistics` | yes |
| `BGW.LocallyFinite.conditioned_degree_pair_event` | `BGW.LocallyFinite.BridgeStatistics` | yes |
| `BGW.LocallyFinite.conditioned_maxDegree_event` | `BGW.LocallyFinite.BridgeStatistics` | yes |
| `BGW.LocallyFinite.conditioned_secondMaxDegree_event` | `BGW.LocallyFinite.BridgeStatistics` | yes |
| `BGW.LocallyFinite.deletedIncrements_law_atom` | `BGW.LocallyFinite.DeletedMaximumDensity` | yes |
| `BGW.LocallyFinite.deletedIncrements_succ_law_atom` | `BGW.LocallyFinite.DeletedMaximumDensity` | yes |
| `BGW.LocallyFinite.deletionWithPosition_succ_atom_eq_uniform_mul_residual` | `BGW.LocallyFinite.DeletedMaximumDensity` | yes |
| `BGW.cond_pi_countExcursions_apply_eq_tsum` | `BGW.LocallyFinite.ExcursionLaw` | yes |
| `BGW.cond_pi_countExcursions_singleton` | `BGW.LocallyFinite.ExcursionLaw` | yes |
| `BGW.cond_pi_countExcursions_singleton_code` | `BGW.LocallyFinite.ExcursionLaw` | yes |
| `BGW.pi_countExcursions` | `BGW.LocallyFinite.ExcursionLaw` | yes |
| `BGW.LocallyFinite.bienaymeLaw_extinctBy` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.bienaymeLaw_extinctBy_succ` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.bienaymeLaw_finiteVertices_eq_iSup` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.bienaymeLaw_finiteVertices_le_of_fixedPoint` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.bienaymeLaw_iUnion_childrenEvent` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.extinctBy_succ_eq` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.finiteVertices_iff_children` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.iUnion_extinctBy` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.isLeast_bienaymeLaw_finiteVertices` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.isLeast_tsum_weight` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.offspringGF_bienaymeLaw_finiteVertices` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.LocallyFinite.tendsto_iterate_offspringGF` | `BGW.LocallyFinite.Extinction` | yes |
| `BGW.countForestBridges_zero` | `BGW.LocallyFinite.FirstPassageLaw` | yes |
| `BGW.pi_countBridges_eq_sum` | `BGW.LocallyFinite.FirstPassageLaw` | yes |
| `BGW.pi_countForestBridges_eq_sum` | `BGW.LocallyFinite.FirstPassageLaw` | yes |
| `BGW.LocallyFinite.finite_forestBelow_iff` | `BGW.LocallyFinite.ForestHeight` | yes |
| `BGW.LocallyFinite.forestBelow` | `BGW.LocallyFinite.ForestHeight` | yes |
| `BGW.LocallyFinite.forestBelow_mass` | `BGW.LocallyFinite.ForestHeight` | yes |
| `BGW.LocallyFinite.forestBelow_tendsto_one` | `BGW.LocallyFinite.ForestHeight` | yes |
| `BGW.LocallyFinite.forestBelow_tendsto_one_of_survivalProb_tendsto_zero` | `BGW.LocallyFinite.ForestHeight` | yes |
| `BGW.LocallyFinite.forestBelow_tendsto_zero` | `BGW.LocallyFinite.ForestHeight` | yes |
| `BGW.LocallyFinite.forestLaw` | `BGW.LocallyFinite.ForestHeight` | yes |
| `BGW.LocallyFinite.forest_height_bounds` | `BGW.LocallyFinite.ForestHeight` | yes |
| `BGW.LocallyFinite.toLocallyFinite_mem_extinctBy_iff` | `BGW.LocallyFinite.ForestHeight` | yes |
| `BGW.LocallyFinite.forestWeight_one_eq_bienaymeLaw_sizeEvent` | `BGW.LocallyFinite.ForestWalkLaw` | yes |
| `BGW.countForestBridges_one` | `BGW.LocallyFinite.ForestWalkLaw` | yes |
| `BGW.forestWeight_one` | `BGW.LocallyFinite.ForestWalkLaw` | yes |
| `BGW.natCast_mul_forestWeight_eq_pi` | `BGW.LocallyFinite.ForestWalkLaw` | yes |
| `BGW.pi_eq_tsum_indicator` | `BGW.LocallyFinite.ForestWalkLaw` | yes |
| `BGW.tsum_forestBridgeWords_walkWeight` | `BGW.LocallyFinite.ForestWalkLaw` | yes |
| `BGW.LocallyFinite.branchAddress` | `BGW.LocallyFinite.Groups` | yes |
| `BGW.LocallyFinite.iid_branch_groups` | `BGW.LocallyFinite.Groups` | yes |
| `BGW.LocallyFinite.bienaymeLaw_apply` | `BGW.LocallyFinite.Law` | yes |
| `BGW.LocallyFinite.bienaymeLaw_leaf` | `BGW.LocallyFinite.Law` | yes |
| `BGW.LocallyFinite.bienaymeLaw_map_degree` | `BGW.LocallyFinite.Law` | yes |
| `BGW.LocallyFinite.measurePreserving_prune` | `BGW.LocallyFinite.Law` | yes |
| `BGW.LocallyFinite.bienaymeLaw_markedSizeEvent` | `BGW.LocallyFinite.MarkedConditioning.Basic` | yes |
| `BGW.LocallyFinite.bienaymeLaw_markedSizeEvent_ne_zero_iff` | `BGW.LocallyFinite.MarkedConditioning.Basic` | yes |
| `BGW.LocallyFinite.markedSizeEvent` | `BGW.LocallyFinite.MarkedConditioning.Basic` | yes |
| `BGW.LocallyFinite.natCast_mul_bienaymeLaw_markedSizeEvent` | `BGW.LocallyFinite.MarkedConditioning.Basic` | yes |
| `BGW.LocallyFinite.pi_bienaymeLaw_forestAEvent` | `BGW.LocallyFinite.MarkedConditioning.Basic` | yes |
| `BGW.LocallyFinite.cond_markedSizeEvent_bridge_of_rotation_invariant` | `BGW.LocallyFinite.MarkedConditioning.Law` | yes |
| `BGW.LocallyFinite.cond_markedSizeEvent_singleton` | `BGW.LocallyFinite.MarkedConditioning.Law` | yes |
| `BGW.LocallyFinite.alSwapDrop_orderedDeleted_tvDist_eq` | `BGW.LocallyFinite.MaximumDeletion` | yes |
| `BGW.LocallyFinite.bridgeCountsLaw` | `BGW.LocallyFinite.MaximumDeletion` | yes |
| `BGW.LocallyFinite.bridgeCountsLaw_rotation_event` | `BGW.LocallyFinite.MaximumDeletion` | yes |
| `BGW.LocallyFinite.conditioned_centeredCountLaw` | `BGW.LocallyFinite.MaximumDeletion` | yes |
| `BGW.LocallyFinite.map_swap_take_eq_map_delete` | `BGW.LocallyFinite.MaximumDeletion` | yes |
| `BGW.LocallyFinite.orderedDeleted_tvDist_le_of_al_criterion` | `BGW.LocallyFinite.MaximumDeletion` | yes |
| `BGW.LocallyFinite.ae_finiteVertices_bienaymeLaw` | `BGW.LocallyFinite.Normalization` | yes |
| `BGW.LocallyFinite.bienaymeLaw_finiteVertices_eq_one` | `BGW.LocallyFinite.Normalization` | yes |
| `BGW.LocallyFinite.tsum_weight_eq_one` | `BGW.LocallyFinite.Normalization` | yes |
| `BGW.LocallyFinite.pruneRaw` | `BGW.LocallyFinite.Prune` | yes |
| `BGW.LocallyFinite.prune_val_of_present` | `BGW.LocallyFinite.Prune` | yes |
| `BGW.LocallyFinite.bienaymeLaw_sizeEvent` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.bienaymeLaw_sizeEvent_eq_tsum_excursions` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff_excursion` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.cond_sizeEvent_eq_zero` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.cond_sizeEvent_self` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.cond_sizeEvent_singleton` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.isProbabilityMeasure_cond_sizeEvent` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.natCast_mul_bienaymeLaw_sizeEvent` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.ncard_present_toLocallyFinite` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.sizeEvent_eq_image` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.LocallyFinite.toLocallyFinite_mem_sizeEvent_iff` | `BGW.LocallyFinite.SizeConditioning` | yes |
| `BGW.StableTrees.DiscreteForest.tailTreeLaw` | `BGW.LocallyFinite.SizeTailConditioning` | yes |
| `BGW.LocallyFinite.survival_geometric_bounds` | `BGW.LocallyFinite.SubcriticalSurvival` | yes |
| `BGW.LocallyFinite.survival_log_div_nat_tendsto` | `BGW.LocallyFinite.SubcriticalSurvival` | yes |
| `BGW.LocallyFinite.survival_ratio_tendsto` | `BGW.LocallyFinite.SubcriticalSurvival` | yes |
| `BGW.LocallyFinite.survival_toReal_tendsto_zero` | `BGW.LocallyFinite.SubcriticalSurvival` | yes |
| `BGW.LocallyFinite.bienaymeLaw_finiteVertices_eq_one_iff` | `BGW.LocallyFinite.Supercritical` | yes |
| `BGW.LocallyFinite.bienaymeLaw_finiteVertices_eq_zero_of_singleton_one` | `BGW.LocallyFinite.Supercritical` | yes |
| `BGW.LocallyFinite.bienaymeLaw_finiteVertices_le_of_offspringGF_le` | `BGW.LocallyFinite.Supercritical` | yes |
| `BGW.LocallyFinite.bienaymeLaw_finiteVertices_lt_one` | `BGW.LocallyFinite.Supercritical` | yes |
| `BGW.LocallyFinite.heightTail_eq_measure_survivalEvent` | `BGW.LocallyFinite.SurvivalBridges` | yes |
| `BGW.LocallyFinite.heightTail_succ` | `BGW.LocallyFinite.SurvivalBridges` | yes |
| `BGW.LocallyFinite.offspringMean` | `BGW.LocallyFinite.SurvivalBridges` | yes |
| `BGW.LocallyFinite.pgfReal` | `BGW.LocallyFinite.SurvivalBridges` | yes |
| `BGW.LocallyFinite.survivalEvent` | `BGW.LocallyFinite.SurvivalBridges` | yes |
| `BGW.LocallyFinite.survival_le_mean_pow` | `BGW.LocallyFinite.SurvivalBridges` | yes |
| `BGW.StableTrees.Survival.realGF_eq_pgfReal` | `BGW.LocallyFinite.SurvivalBridges` | yes |
| `BGW.LocallyFinite.continuous_child` | `BGW.LocallyFinite.Topology` | yes |
| `BGW.LocallyFinite.continuous_degree` | `BGW.LocallyFinite.Topology` | yes |
| `BGW.LocallyFinite.instPolishSpaceTree` | `BGW.LocallyFinite.Topology` | yes |
| `BGW.LocallyFinite.isClosed_canonical` | `BGW.LocallyFinite.Topology` | yes |
| `BGW.LocallyFinite.IsBienayme.eq_bienaymeLaw` | `BGW.LocallyFinite.Unique` | yes |
| `BGW.LocallyFinite.IsBienayme.unique` | `BGW.LocallyFinite.Unique` | yes |
| `BGW.LocallyFinite.exists_unique_bienaymeLaw` | `BGW.LocallyFinite.Unique` | yes |
| `BGW.LocallyFinite.natCast_mul_bienaymeLaw_sizeEvent_eq_pi` | `BGW.LocallyFinite.WalkLaw` | yes |
| `BGW.exists_stepWord_eq` | `BGW.LocallyFinite.WalkLaw` | yes |
| `BGW.exists_stepWord_eq_of_entries` | `BGW.LocallyFinite.WalkLaw` | yes |
| `BGW.pi_countBridges` | `BGW.LocallyFinite.WalkLaw` | yes |
| `BGW.stepWord` | `BGW.LocallyFinite.WalkLaw` | yes |
| `BGW.tsum_bridgeWords_walkWeight` | `BGW.LocallyFinite.WalkLaw` | yes |

## `BGW.Looptrees`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Looptrees.dimH_codedLooptree_univ_le_of_holder_projection` | `BGW.Looptrees.Dimension` (opt-in closure) | no |

## `BGW.MetricMeasure`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.ContinuumTrees.Coding.continuous_forgetToGH` | `BGW.MetricMeasure.RootedUnderlyingGH` | yes |
| `BGW.ContinuumTrees.Coding.forgetToGH` | `BGW.MetricMeasure.RootedUnderlyingGH` | yes |
| `BGW.ContinuumTrees.Coding.tendsto_map_forgetToGH` | `BGW.MetricMeasure.RootedUnderlyingGH` | yes |
| `BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability` | `BGW.MetricMeasure.WeakPerturbation` | yes |

## `BGW.Multitype`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Multitype.TwoType.TwoTypeTree` | `BGW.Multitype.TwoType.Basic` (opt-in closure) | no |
| `BGW.Multitype.TwoType.sizePMF` | `BGW.Multitype.TwoType.Basic` (opt-in closure) | no |
| `BGW.Multitype.TwoType.twoTypeWeight` | `BGW.Multitype.TwoType.Basic` (opt-in closure) | no |
| `BGW.Multitype.TwoType.jsCollapseEven` | `BGW.Multitype.TwoType.JansonStefansson` (opt-in closure) | no |
| `BGW.Multitype.TwoType.jsCollapseSizeEquiv` | `BGW.Multitype.TwoType.JansonStefansson` (opt-in closure) | no |
| `BGW.Multitype.TwoType.jsExpandEven` | `BGW.Multitype.TwoType.JansonStefansson` (opt-in closure) | no |
| `BGW.Multitype.TwoType.coe_twoTypeWeight_noncrossingPartition_jsCollapseEven` | `BGW.Multitype.TwoType.NoncrossingPartitionCollapse` (opt-in closure) | no |
| `BGW.Multitype.TwoType.map_sizePMF_noncrossingPartitionWeights_jsCollapse` | `BGW.Multitype.TwoType.NoncrossingPartitionCollapse` (opt-in closure) | no |

## `BGW.Probability`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Probability.allBelow_tendsto_one` | `BGW.Probability.ForestMaximum` | yes |
| `BGW.Probability.allBelow_tendsto_zero` | `BGW.Probability.ForestMaximum` | yes |
| `BGW.Probability.finiteIidLaw` | `BGW.Probability.ForestMaximum` | yes |
| `BGW.Probability.iid_maximum_bounds` | `BGW.Probability.ForestMaximum` | yes |
| `BGW.Probability.exists_tendsto_of_exponential_laplace_limit` | `BGW.Probability.LaplaceContinuity` | yes |
| `BGW.Probability.tendsto_of_exponential_laplace_limit_of_laplace_eq` | `BGW.Probability.LaplaceContinuity` | yes |
| `BGW.Probability.measure_eq_of_laplace_eq_Ioi` | `BGW.Probability.LaplaceUniqueness` | yes |
| `BGW.Probability.OneLargeJump.ArmendarizLoulakis.alSwapDrop` | `BGW.Probability.OneLargeJump.ArmendarizLoulakis` | yes |
| `BGW.Probability.OneLargeJump.ArmendarizLoulakis.al_criterion` | `BGW.Probability.OneLargeJump.ArmendarizLoulakis` | yes |
| `BGW.Probability.OneLargeJump.ArmendarizLoulakis.al_fixed_estimate` | `BGW.Probability.OneLargeJump.ArmendarizLoulakis` | yes |
| `BGW.Probability.OneLargeJump.eventually_abs_mul_integral_weightedMarkTail_sub_le` | `BGW.Probability.OneLargeJump.CauchyMarkedSum` | no |
| `BGW.Probability.OneLargeJump.measure_lt_eq_lintegral_weightedMarkTail_of_laplace` | `BGW.Probability.OneLargeJump.CauchyMarkedSum` | no |
| `BGW.Probability.OneLargeJump.tendsto_mul_integral_weightedMarkTail` | `BGW.Probability.OneLargeJump.CauchyMarkedSum` | no |
| `BGW.Probability.RandomWalk.intWalk` | `BGW.Probability.RandomWalk.Defs` | yes |
| `BGW.Probability.RandomWalk.mean` | `BGW.Probability.RandomWalk.Defs` | yes |
| `BGW.Probability.exists_probabilitySpace_tendsto_ae_of_tendsto` | `BGW.Probability.SeparableRepresentation` | yes |
| `BGW.Probability.exists_probabilitySpace_tendsto_ae_of_tendsto_metric` | `BGW.Probability.SeparableRepresentation` | yes |
| `BGW.Probability.exists_tendsto_ae_of_tendsto` | `BGW.Probability.SkorokhodRepresentation` | yes |
| `BGW.Probability.SublinearLog.exists_nonneg_sublinear_log_rate` | `BGW.Probability.Subexponential` | yes |
| `BGW.Probability.SublinearLog.exp_lower_iff_log_div_tendsto_zero` | `BGW.Probability.Subexponential` | yes |
| `BGW.Probability.tendsto_integral_abs_pow_of_common_tail` | `BGW.Probability.TailMoments` | yes |
| `BGW.Probability.uniformIntegrable_of_common_tail` | `BGW.Probability.TailMoments` | yes |
| `BGW.Probability.TimeChange.LogJumpGeneratorData.P` | `BGW.Probability.TimeChange.LogJumpData` | no |
| `BGW.Probability.TotalVariation.tvDist_le_of_forall_set` | `BGW.Probability.TotalVariation.Bounds` | yes |
| `BGW.Probability.TotalVariation.tvDist_le_of_forall_set_prob` | `BGW.Probability.TotalVariation.Bounds` | yes |
| `BGW.Probability.TotalVariation.etvDist_eq_tsum_enorm` | `BGW.Probability.TotalVariation.Discrete` | yes |
| `BGW.Probability.TotalVariation.etvDist_map_le` | `BGW.Probability.TotalVariation.Discrete` | yes |
| `BGW.Probability.TotalVariation.tvDist_eq_tsum_abs` | `BGW.Probability.TotalVariation.Discrete` | yes |
| `BGW.Probability.TotalVariation.tvDist_le_of_density_on_of_nonneg` | `BGW.Probability.TotalVariation.Discrete` | yes |
| `BGW.Probability.TotalVariation.tvDist_map_le` | `BGW.Probability.TotalVariation.Discrete` | yes |
| `BGW.Probability.aemeasurable_of_ae_continuousAt` | `BGW.Probability.WeakConvergence` | yes |
| `BGW.Probability.countable_setOf_measure_frontier_ne_zero` | `BGW.Probability.WeakConvergence` | yes |
| `BGW.Probability.tendsto_map_of_ae_continuousAt` | `BGW.Probability.WeakConvergence` | yes |
| `BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error` | `BGW.Probability.WeakConvergence` | yes |
| `BGW.Probability.tendsto_of_tendsto_approx` | `BGW.Probability.WeakConvergence` | yes |
| `BGW.Probability.WeightedBridge.Bridge` | `BGW.Probability.WeightedBridge.Basic` | yes |
| `BGW.Probability.WeightedBridge.law` | `BGW.Probability.WeightedBridge.Basic` | yes |
| `BGW.Probability.WeightedBridge.law_eq_weightedFinitePMFNNReal` | `BGW.Probability.WeightedBridge.Basic` | yes |
| `BGW.Probability.WeightedBridge.law_tilt` | `BGW.Probability.WeightedBridge.Basic` | yes |
| `BGW.Probability.WeightedBridge.normalizer` | `BGW.Probability.WeightedBridge.Basic` | yes |
| `BGW.Probability.WeightedBridge.normalizer_tilt` | `BGW.Probability.WeightedBridge.Basic` | yes |
| `BGW.Probability.WeightedBridge.tilt` | `BGW.Probability.WeightedBridge.Basic` | yes |
| `BGW.Probability.WeightedBridge.weight` | `BGW.Probability.WeightedBridge.Basic` | yes |
| `BGW.Probability.WeightedBridge.weight_tilt` | `BGW.Probability.WeightedBridge.Basic` | yes |
| `BGW.Probability.WeightedBridge.conditionedIidMeasure` | `BGW.Probability.WeightedBridge.Conditioning` | yes |
| `BGW.Probability.WeightedBridge.conditionedIidMeasure_eq_zero_iff` | `BGW.Probability.WeightedBridge.Conditioning` | yes |
| `BGW.Probability.WeightedBridge.iidStepMeasure_sumEvent` | `BGW.Probability.WeightedBridge.Conditioning` | yes |
| `BGW.Probability.WeightedBridge.map_val_law_toMeasure_eq_conditionedIidMeasure` | `BGW.Probability.WeightedBridge.Conditioning` | yes |
| `BGW.Probability.WeightedBridge.map_val_law_toMeasure_eq_conditionedIidMeasure_tilt` | `BGW.Probability.WeightedBridge.Conditioning` | yes |
| `BGW.Probability.WeightedBridge.positionLaw_toMeasure_eq_map_conditionedIidMeasure` | `BGW.Probability.WeightedBridge.Conditioning` | yes |
| `BGW.Probability.WeightedBridge.positionLaw_toMeasure_eq_map_conditionedIidMeasure_tilt` | `BGW.Probability.WeightedBridge.Conditioning` | yes |
| `BGW.Probability.WeightedBridge.positionEquiv` | `BGW.Probability.WeightedBridge.Positions` | yes |
| `BGW.Probability.WeightedBridge.positionLaw` | `BGW.Probability.WeightedBridge.Positions` | yes |
| `BGW.Probability.WeightedBridge.positionLaw_tilt` | `BGW.Probability.WeightedBridge.Positions` | yes |
| `BGW.Probability.WordStatistics.listMaxDegree` | `BGW.Probability.WordStatistics.Basic` | yes |
| `BGW.Probability.WordStatistics.listSecondMaxDegree` | `BGW.Probability.WordStatistics.Basic` | yes |
| `BGW.Probability.WordStatistics.deleteMaxCounts` | `BGW.Probability.WordStatistics.DeleteMaximum` | yes |
| `BGW.Probability.WordStatistics.deletedMaximumWord` | `BGW.Probability.WordStatistics.DeleteMaximum` | yes |
| `BGW.Probability.WordStatistics.maxDegree_eq_neg_deleted_sum` | `BGW.Probability.WordStatistics.DeleteMaximum` | yes |
| `BGW.Probability.WordStatistics.deleteMaxCounts_insertNth` | `BGW.Probability.WordStatistics.Insertion` | yes |
| `BGW.Probability.WordStatistics.swapFirstMaxToLast` | `BGW.Probability.WordStatistics.MaximumSwap` | yes |
| `BGW.Probability.WordStatistics.take_swap_rotate_eq_delete` | `BGW.Probability.WordStatistics.MaximumSwap` | yes |

## `BGW.Skorokhod`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Skorokhod.isTightMeasureSet_of_aldous` | `BGW.Skorokhod.AldousCriterion` | yes |
| `BGW.Skorokhod.isTightMeasureSet_of_aldous_fixedTimes` | `BGW.Skorokhod.AldousCriterion` | yes |
| `BGW.Skorokhod.IsStopTime` | `BGW.Skorokhod.AldousCriterionBasic` | yes |
| `BGW.Skorokhod.D` | `BGW.Skorokhod.Basic` | yes |
| `BGW.Skorokhod.D.isCadlag'` | `BGW.Skorokhod.Basic` | yes |
| `BGW.Skorokhod.dist_eq_j1Dist` | `BGW.Skorokhod.Basic` | yes |
| `BGW.Skorokhod.dist_le_iSup_dist` | `BGW.Skorokhod.Basic` | yes |
| `BGW.Skorokhod.instMetricSpace` | `BGW.Skorokhod.Basic` | yes |
| `BGW.Skorokhod.isBounded_range` | `BGW.Skorokhod.Basic` | yes |
| `BGW.Skorokhod.isCadlag` | `BGW.Skorokhod.Basic` | yes |
| `BGW.Skorokhod.j1Dist` | `BGW.Skorokhod.Basic` | yes |
| `BGW.Skorokhod.tendsto_iff_exists_timeChange` | `BGW.Skorokhod.Basic` | yes |
| `BGW.Skorokhod.dist_le_exp_j1CompleteDist_sub_one` | `BGW.Skorokhod.CompleteMetricComparison` | yes |
| `BGW.Skorokhod.instCompleteSpaceDComplete` | `BGW.Skorokhod.CompleteMetricCompleteness` | yes |
| `BGW.Skorokhod.instIsCompletelyMetrizableSpace` | `BGW.Skorokhod.CompleteMetricCompleteness` | yes |
| `BGW.Skorokhod.j1CompleteDist` | `BGW.Skorokhod.CompleteMetricCore` | yes |
| `BGW.Skorokhod.DComplete` | `BGW.Skorokhod.CompleteMetricSpace` | yes |
| `BGW.Skorokhod.instMetricSpaceDComplete` | `BGW.Skorokhod.CompleteMetricSpace` | yes |
| `BGW.Skorokhod.TimeChange.logSlope` | `BGW.Skorokhod.CompleteMetricTimeChange` | yes |
| `BGW.Skorokhod.dist_toDComplete` | `BGW.Skorokhod.CompleteMetricTopology` | yes |
| `BGW.Skorokhod.lipschitzWith_one_ofContinuous` | `BGW.Skorokhod.Continuous` | yes |
| `BGW.Skorokhod.ofContinuous` | `BGW.Skorokhod.Continuous` | yes |
| `BGW.Skorokhod.tendsto_iSup_dist_of_tendsto_ofContinuous` | `BGW.Skorokhod.Continuous` | yes |
| `BGW.Skorokhod.isClosedEmbedding_ofContinuous` | `BGW.Skorokhod.ContinuousEmbedding` | yes |
| `BGW.Skorokhod.DLoc` | `BGW.Skorokhod.DLocBasic` | yes |
| `BGW.Skorokhod.DLoc.ext_of_restrict` | `BGW.Skorokhod.DLocBasic` | yes |
| `BGW.Skorokhod.DLoc.filtration` | `BGW.Skorokhod.DLocBasic` | yes |
| `BGW.Skorokhod.bddAbove_absJump` | `BGW.Skorokhod.Jump` | yes |
| `BGW.Skorokhod.bddAbove_maxJump` | `BGW.Skorokhod.Jump` | yes |
| `BGW.Skorokhod.lipschitzWith_two_maxAbsJump` | `BGW.Skorokhod.Jump` | yes |
| `BGW.Skorokhod.lipschitzWith_two_maxJump` | `BGW.Skorokhod.Jump` | yes |
| `BGW.Skorokhod.maxAbsJump` | `BGW.Skorokhod.Jump` | yes |
| `BGW.Skorokhod.maxJump` | `BGW.Skorokhod.Jump` | yes |
| `BGW.Skorokhod.maxJump_eq_zero_iff_continuous_of_leftLim_le` | `BGW.Skorokhod.Jump` | yes |
| `BGW.Skorokhod.maxJump_eq_zero_of_continuous` | `BGW.Skorokhod.Jump` | yes |
| `BGW.Skorokhod.measurable_eval` | `BGW.Skorokhod.Measurable` | yes |
| `BGW.Skorokhod.measurable_eval_top` | `BGW.Skorokhod.Measurable` | yes |
| `BGW.Skorokhod.measurable_eval_zero` | `BGW.Skorokhod.Measurable` | yes |
| `BGW.Skorokhod.measurable_eval₂` | `BGW.Skorokhod.Measurable` | yes |
| `BGW.Skorokhod.measurable_leftLim_eval` | `BGW.Skorokhod.Measurable` | yes |
| `BGW.Skorokhod.eq_of_eval_eq_on_dense` | `BGW.Skorokhod.MeasurableCylinders` | yes |
| `BGW.Skorokhod.measurableSpace_eq_iSup_comap_eval` | `BGW.Skorokhod.MeasurableCylinders` | yes |
| `BGW.Skorokhod.measurable_iInf_eval` | `BGW.Skorokhod.MeasurableExtrema` | yes |
| `BGW.Skorokhod.measurable_iSup_eval` | `BGW.Skorokhod.MeasurableExtrema` | yes |
| `BGW.Skorokhod.countable_setOf_measure_jump_ne_zero` | `BGW.Skorokhod.MeasurableJumps` | yes |
| `BGW.Skorokhod.ext_of_finiteDimensional` | `BGW.Skorokhod.MeasurableLaws` | yes |
| `BGW.Skorokhod.measurable_restrict` | `BGW.Skorokhod.MeasurableMaps` | yes |
| `BGW.Skorokhod.measurable_timeSpaceScale_fixed` | `BGW.Skorokhod.MeasurableMaps` | yes |
| `BGW.Skorokhod.dist_stopContinuous_le` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.exists_eq_maxJump` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.leftLim_vervaatD_wrap` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.maxJump_eq_zero_iff` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.prodWithCont_splitProdWithCont` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.restrictContinuous` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.splitProdWithCont` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.stopContinuous` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.tendsto_continuous_of_tendsto_restrict_of_oscillation` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.tendsto_map_splitProdWithCont` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.vervaatD_jump_of_ne_wrap` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.vervaatD_wrap` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.vervaatD_wrap_sub_leftLim` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.vervaatWrapTime` | `BGW.Skorokhod.OptionalGaps` | yes |
| `BGW.Skorokhod.bounded_and_modulus_of_isCompact_closure` | `BGW.Skorokhod.PolishTightness` | yes |
| `BGW.Skorokhod.exists_tendsto_ae_of_tendsto_D` | `BGW.Skorokhod.PolishTightness` | yes |
| `BGW.Skorokhod.isCompact_closure_iff_bounded_and_modulus` | `BGW.Skorokhod.PolishTightness` | yes |
| `BGW.Skorokhod.isTightMeasureSet_iff_isCompact_closure_D` | `BGW.Skorokhod.PolishTightness` | yes |
| `BGW.Skorokhod.isTightMeasureSet_range_iff_limsup` | `BGW.Skorokhod.PolishTightness` | yes |
| `BGW.Skorokhod.polishSpace_D` | `BGW.Skorokhod.PolishTightness` | yes |
| `BGW.Skorokhod.standardBorelSpace_D` | `BGW.Skorokhod.PolishTightness` | yes |
| `BGW.Skorokhod.ext_of_restrict` | `BGW.Skorokhod.Prefix` | yes |
| `BGW.Skorokhod.map_extendConst_restrict` | `BGW.Skorokhod.Prefix` | yes |
| `BGW.Skorokhod.measurable_restrict_of_nonneg` | `BGW.Skorokhod.Prefix` | yes |
| `BGW.Skorokhod.measurable_stop_of_nonneg` | `BGW.Skorokhod.Prefix` | yes |
| `BGW.Skorokhod.tendsto_map_stop` | `BGW.Skorokhod.Prefix` | yes |
| `BGW.Skorokhod.tendsto_of_tendsto_restrict_of_oscillation` | `BGW.Skorokhod.Prefix` | yes |
| `BGW.Skorokhod.continuous_prodCont` | `BGW.Skorokhod.ProductPaths` | yes |
| `BGW.Skorokhod.continuous_prodWithCont` | `BGW.Skorokhod.ProductPaths` | yes |
| `BGW.Skorokhod.prodCont` | `BGW.Skorokhod.ProductPaths` | yes |
| `BGW.Skorokhod.prodWithCont` | `BGW.Skorokhod.ProductPaths` | yes |
| `BGW.Skorokhod.tendsto_prodCont` | `BGW.Skorokhod.ProductPaths` | yes |
| `BGW.Skorokhod.continuousAt_eval` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.dist_stop_le` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.extendConst` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.lipschitzWith_one_eval_right` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.lipschitzWith_one_eval_zero` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.lipschitzWith_one_extendConst` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.lipschitzWith_one_iInf` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.lipschitzWith_one_iSup` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.restrict` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.stop` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.stop_eq_extendConst_restrict` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.tendsto_stop_nhdsLT` | `BGW.Skorokhod.Restrict` | yes |
| `BGW.Skorokhod.continuousAt_oscillationFrom` | `BGW.Skorokhod.RestrictContinuity` | yes |
| `BGW.Skorokhod.continuousAt_restrict` | `BGW.Skorokhod.RestrictContinuity` | yes |
| `BGW.Skorokhod.continuousAt_stop` | `BGW.Skorokhod.RestrictContinuity` | yes |
| `BGW.Skorokhod.measurable_reverseBridge` | `BGW.Skorokhod.ReverseBridge` | yes |
| `BGW.Skorokhod.reverseBridge` | `BGW.Skorokhod.ReverseBridge` | yes |
| `BGW.Skorokhod.reverseBridgeFun` | `BGW.Skorokhod.ReverseBridge` | yes |
| `BGW.Skorokhod.reverseBridge_eq_reverseIncrements` | `BGW.Skorokhod.ReverseBridge` | yes |
| `BGW.Skorokhod.reverseIncrements` | `BGW.Skorokhod.ReverseIncrements` | yes |
| `BGW.Skorokhod.continuousAt_timeSpaceScale` | `BGW.Skorokhod.Scaling` | yes |
| `BGW.Skorokhod.timeSpaceScale` | `BGW.Skorokhod.Scaling` | yes |
| `BGW.Skorokhod.continuous_timeSpaceScaleC` | `BGW.Skorokhod.ScalingContinuous` | yes |
| `BGW.Skorokhod.timeSpaceScaleC` | `BGW.Skorokhod.ScalingContinuous` | yes |
| `BGW.Skorokhod.instSeparableSpace` | `BGW.Skorokhod.Separable` | yes |
| `BGW.Skorokhod.shiftIncrement` | `BGW.Skorokhod.ShiftIncrement` | yes |
| `BGW.Skorokhod.countable_setOf_jump_ne` | `BGW.Skorokhod.StepApprox` | yes |
| `BGW.Skorokhod.exists_uniform_step_approximation` | `BGW.Skorokhod.StepApprox` | yes |
| `BGW.Skorokhod.finite_setOf_jump_gt` | `BGW.Skorokhod.StepApprox` | yes |
| `BGW.Skorokhod.measurable_dyadicRightTime` | `BGW.Skorokhod.StepApprox` | yes |
| `BGW.Skorokhod.tendsto_dyadicRightTime` | `BGW.Skorokhod.StepApprox` | yes |
| `BGW.Skorokhod.cadlagModulus` | `BGW.Skorokhod.Tightness` | yes |
| `BGW.Skorokhod.cadlagModulus_mono` | `BGW.Skorokhod.Tightness` | yes |
| `BGW.Skorokhod.exists_isBounded_values_of_isCompact` | `BGW.Skorokhod.Tightness` | yes |
| `BGW.Skorokhod.exists_partition_of_cadlagModulus_lt` | `BGW.Skorokhod.Tightness` | yes |
| `BGW.Skorokhod.exists_uniform_cadlagModulus_of_isCompact` | `BGW.Skorokhod.Tightness` | yes |
| `BGW.Skorokhod.isCompact_closure_of_cadlagModulus` | `BGW.Skorokhod.Tightness` | yes |
| `BGW.Skorokhod.isTightMeasureSet_of_cadlagModulus` | `BGW.Skorokhod.Tightness` | yes |
| `BGW.Skorokhod.isTightMeasureSet_of_cadlagModulus_eventually` | `BGW.Skorokhod.Tightness` | yes |
| `BGW.Skorokhod.tendsto_cadlagModulus` | `BGW.Skorokhod.Tightness` | yes |
| `BGW.Skorokhod.TimeChange` | `BGW.Skorokhod.TimeChange` | yes |
| `BGW.Skorokhod.TimeChange.abs_sub_le` | `BGW.Skorokhod.TimeChange` | yes |
| `BGW.Skorokhod.TimeChange.apply_top` | `BGW.Skorokhod.TimeChange` | yes |
| `BGW.Skorokhod.TimeChange.apply_zero` | `BGW.Skorokhod.TimeChange` | yes |
| `BGW.Skorokhod.exists_min_leftLim` | `BGW.Skorokhod.Vervaat` | yes |
| `BGW.Skorokhod.min_leftLim_vervaatTime` | `BGW.Skorokhod.Vervaat` | yes |
| `BGW.Skorokhod.vervaatTime` | `BGW.Skorokhod.Vervaat` | yes |
| `BGW.Skorokhod.vervaatTime_le` | `BGW.Skorokhod.Vervaat` | yes |
| `BGW.Skorokhod.exists_vervaat_timeChange_bound` | `BGW.Skorokhod.VervaatAligned` | no |
| `BGW.Skorokhod.vervaatD_ofContinuous` | `BGW.Skorokhod.VervaatComparison` | yes |
| `BGW.Skorokhod.vervaatTime_ofContinuous` | `BGW.Skorokhod.VervaatComparison` | yes |
| `BGW.Skorokhod.continuousAt_vervaatD` | `BGW.Skorokhod.VervaatContinuity` | yes |
| `BGW.Skorokhod.continuousAt_vervaatD_wrap` | `BGW.Skorokhod.VervaatContinuity` | yes |
| `BGW.Skorokhod.vervaatD_one_of_continuousAt` | `BGW.Skorokhod.VervaatContinuity` | yes |
| `BGW.Skorokhod.vervaatD_zero_of_continuousAt` | `BGW.Skorokhod.VervaatContinuity` | yes |
| `BGW.Skorokhod.measurable_vervaatD` | `BGW.Skorokhod.VervaatMeasurable` | yes |
| `BGW.Skorokhod.vervaatTime_le_iff_prefix_inf` | `BGW.Skorokhod.VervaatMeasurable` | yes |
| `BGW.Skorokhod.continuousAt_vervaatTime` | `BGW.Skorokhod.VervaatMinimumContinuity` | no |
| `BGW.Skorokhod.isCadlag_rotate` | `BGW.Skorokhod.VervaatRotate` | yes |
| `BGW.Skorokhod.vervaatD` | `BGW.Skorokhod.VervaatRotate` | yes |
| `BGW.Skorokhod.exists_rotated_timeChange` | `BGW.Skorokhod.VervaatRotationTimeChange` | no |
| `BGW.Skorokhod.isTreeExcursion_rotate_vervaatIndex` | `BGW.Skorokhod.VervaatStep` | yes |
| `BGW.Skorokhod.stepPath` | `BGW.Skorokhod.VervaatStep` | yes |
| `BGW.Skorokhod.vervaatD_stepPath` | `BGW.Skorokhod.VervaatStep` | yes |
| `BGW.Skorokhod.vervaatIndex` | `BGW.Skorokhod.VervaatStep` | yes |
| `BGW.Skorokhod.vervaatTime_stepPath` | `BGW.Skorokhod.VervaatStep` | yes |
| `BGW.Skorokhod.exists_local_timeChange` | `BGW.Skorokhod.VervaatWindow` | no |
| `BGW.Skorokhod.exists_aligned_timeChange` | `BGW.Skorokhod.VervaatWindowApproximation` | no |

## `BGW.Spine`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.Spine.exists_survivedGeneration_smallBall` | `BGW.Spine.SurvivedGenerationTail` (opt-in closure) | no |
| `BGW.Spine.VertexMarks` | `BGW.Spine.VertexMarks` (opt-in closure) | no |
| `BGW.Spine.iidVertexMarkKernel` | `BGW.Spine.VertexMarks` (opt-in closure) | no |
| `BGW.Spine.iidVertexMarkLaw_map_depthZero` | `BGW.Spine.VertexMarks` (opt-in closure) | no |
| `BGW.Spine.iidVertexMarkVectorLaw_eq` | `BGW.Spine.VertexMarks` (opt-in closure) | no |
| `BGW.Spine.iidVertexMarkedLaw_map_fst` | `BGW.Spine.VertexMarks` (opt-in closure) | no |
| `BGW.Spine.iidVertexMarkedLaw_map_markedTruncate` | `BGW.Spine.VertexMarks` (opt-in closure) | no |

## `BGW.StableTrees`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.StableTrees.Attraction.tailQuantile` | `BGW.StableTrees.Attraction.Defs` | yes |
| `BGW.StableTrees.Attraction.sizeProb_pos_iff` | `BGW.StableTrees.Attraction.SizeProbability` | yes |
| `BGW.StableTrees.StableCompletedSpace` | `BGW.StableTrees.AugmentedStrongMarkov` | yes |
| `BGW.StableTrees.condExp_reflectedFutureAt_augmented` | `BGW.StableTrees.AugmentedStrongMarkov` | yes |
| `BGW.StableTrees.stableAugmentedFiltration` | `BGW.StableTrees.AugmentedStrongMarkov` | yes |
| `BGW.StableTrees.bridgePrefixLaw` | `BGW.StableTrees.BridgePrefix` | yes |
| `BGW.StableTrees.bridgePrefixLaw_unique` | `BGW.StableTrees.BridgePrefix` | yes |
| `BGW.StableTrees.bridgePrefixWeight` | `BGW.StableTrees.BridgePrefix` | yes |
| `BGW.StableTrees.bridgePrefix_consistent` | `BGW.StableTrees.BridgePrefix` | yes |
| `BGW.StableTrees.bridgePrefix_family` | `BGW.StableTrees.BridgePrefix` | yes |
| `BGW.StableTrees.bridgePrefix_mass_one` | `BGW.StableTrees.BridgePrefix` | yes |
| `BGW.StableTrees.map_restrict_stableBridgeLaw` | `BGW.StableTrees.BridgeProjective` | yes |
| `BGW.StableTrees.stableBridgeLaw_endpoints` | `BGW.StableTrees.BridgeProjective` | yes |
| `BGW.StableTrees.closeBridge` | `BGW.StableTrees.BridgeProjectiveClose` | yes |
| `BGW.StableTrees.measurable_closeBridge` | `BGW.StableTrees.BridgeProjectiveClose` | yes |
| `BGW.StableTrees.stableBridgeLaw` | `BGW.StableTrees.BridgeProjectiveClose` | yes |
| `BGW.StableTrees.bridgeOpenLaw` | `BGW.StableTrees.BridgeProjectiveOpen` | yes |
| `BGW.StableTrees.bridgePrefixProb_compatible` | `BGW.StableTrees.BridgeProjectiveOpen` | yes |
| `BGW.StableTrees.exists_unique_bridgeOpenLaw` | `BGW.StableTrees.BridgeProjectiveOpen` | yes |
| `BGW.StableTrees.bridgeOpenLaw_ae_terminal_limit` | `BGW.StableTrees.BridgeProjectivePinning` | yes |
| `BGW.StableTrees.bridgeOpen_ae_terminal_limit` | `BGW.StableTrees.BridgeProjectivePinning` | yes |
| `BGW.StableTrees.BrownianIdentification.levyExcLaw_two` | `BGW.StableTrees.BrownianExcursion` | yes |
| `BGW.StableTrees.BrownianIdentification.vervaat_smul` | `BGW.StableTrees.BrownianExcursion` | yes |
| `BGW.StableTrees.ae_heightLoc_two` | `BGW.StableTrees.BrownianHeight` | yes |
| `BGW.StableTrees.BrownianIdentification.bridgePrefixWeight_two` | `BGW.StableTrees.BrownianIdentification` | yes |
| `BGW.StableTrees.BrownianIdentification.stableBridgeLaw_two` | `BGW.StableTrees.BrownianIdentification` | yes |
| `BGW.StableTrees.BrownianIdentification.stableDensity_two` | `BGW.StableTrees.BrownianIdentification` | yes |
| `BGW.StableTrees.BrownianIdentification.excLaw_two` | `BGW.StableTrees.BrownianPair` | yes |
| `BGW.StableTrees.BrownianIdentification.excLaw_two_map_diag` | `BGW.StableTrees.BrownianPair` | yes |
| `BGW.StableTrees.BrownianIdentification.excLaw_two_map_snd` | `BGW.StableTrees.BrownianPair` | yes |
| `BGW.StableTrees.BrownianIdentification.measurable_sqrtTwoPair` | `BGW.StableTrees.BrownianPair` | yes |
| `BGW.StableTrees.StableDomain` | `BGW.StableTrees.Defs` | yes |
| `BGW.StableTrees.DiscreteForest.firstExcursionPath_law` | `BGW.StableTrees.DiscreteForestFirstExcursion` | yes |
| `BGW.StableTrees.DiscreteForest.firstExcursionTime_law` | `BGW.StableTrees.DiscreteForestFirstExcursion` | yes |
| `BGW.StableTrees.DiscreteForest.firstExcursion_law` | `BGW.StableTrees.DiscreteForestFirstExcursion` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactContourLaw_of_aperiodic` | `BGW.StableTrees.ExactContourAperiodic` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightContourLaw_of_aperiodic` | `BGW.StableTrees.ExactContourAperiodic` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightContourLaw_of_attracted_of_aperiodic` | `BGW.StableTrees.ExactContourAperiodic` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightLibContourLaw_of_aperiodic` | `BGW.StableTrees.ExactContourAperiodic` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightLibContourLaw_of_attracted_of_aperiodic` | `BGW.StableTrees.ExactContourAperiodic` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactContourLaw` | `BGW.StableTrees.ExactContourConvergence` | yes |
| `BGW.StableTrees.ExactContour.tendsto_contourHeightError` | `BGW.StableTrees.ExactContourGlobal` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightContourLaw` | `BGW.StableTrees.ExactContourJoint` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightLibContourLaw` | `BGW.StableTrees.ExactContourJoint` | yes |
| `BGW.StableTrees.ae_straddleEnd_eq_sInf` | `BGW.StableTrees.ExcursionGaps` | yes |
| `BGW.StableTrees.ae_straddleStart_eq_sSup` | `BGW.StableTrees.ExcursionGaps` | yes |
| `BGW.StableTrees.excursionAt_scaling` | `BGW.StableTrees.ExcursionGapsIto` | yes |
| `BGW.StableTrees.excursionAt_unique` | `BGW.StableTrees.ExcursionGapsIto` | yes |
| `BGW.StableTrees.measure_lifetime_excursionAt` | `BGW.StableTrees.ExcursionGapsIto` | yes |
| `BGW.StableTrees.condExp_reflectedFutureAt` | `BGW.StableTrees.ExcursionGapsStrongMarkov` | yes |
| `BGW.StableTrees.reflectedFutureAt` | `BGW.StableTrees.ExcursionGapsStrongMarkov` | yes |
| `BGW.StableTrees.reflectedFutureAt_apply` | `BGW.StableTrees.ExcursionGapsStrongMarkov` | yes |
| `BGW.StableTrees.reflectedStateAt` | `BGW.StableTrees.ExcursionGapsStrongMarkov` | yes |
| `BGW.StableTrees.IsExcursionHeightVersion` | `BGW.StableTrees.ExcursionHeightBasic` | yes |
| `BGW.StableTrees.excursionHeight` | `BGW.StableTrees.ExcursionHeightBasic` | yes |
| `BGW.StableTrees.excursionHeight_eq_zero_of_lifetime_le` | `BGW.StableTrees.ExcursionHeightBasic` | yes |
| `BGW.StableTrees.excursionHeight_nonneg` | `BGW.StableTrees.ExcursionHeightBasic` | yes |
| `BGW.StableTrees.excursionHeight_zero` | `BGW.StableTrees.ExcursionHeightBasic` | yes |
| `BGW.StableTrees.heightPrefixAE` | `BGW.StableTrees.ExcursionHeightBasic` | yes |
| `BGW.StableTrees.ae_exists_isExcursionHeightVersion` | `BGW.StableTrees.ExcursionHeightExcursionMeasure` | yes |
| `BGW.StableTrees.ae_heightPrefixAE_excursionRestrict` | `BGW.StableTrees.ExcursionHeightExcursionMeasure` | yes |
| `BGW.StableTrees.ae_heightLoc_eq_heightUniv_ae` | `BGW.StableTrees.ExcursionHeightHost` | yes |
| `BGW.StableTrees.ae_heightPrefixAE_eq_heightPrefix` | `BGW.StableTrees.ExcursionHeightHost` | yes |
| `BGW.StableTrees.heightApprox_tendstoInMeasure_excursionHeight` | `BGW.StableTrees.ExcursionHeightIdentification` | yes |
| `BGW.StableTrees.ae_heightLoc_jumpExcursion` | `BGW.StableTrees.ExcursionHeightLocality` | yes |
| `BGW.StableTrees.ae_excursionHeight_normalize` | `BGW.StableTrees.ExcursionHeightNormalization` | yes |
| `BGW.StableTrees.ae_excursionHeight_pos` | `BGW.StableTrees.ExcursionHeightPositivity` | yes |
| `BGW.StableTrees.ae_excursionHeight_pos_unit` | `BGW.StableTrees.ExcursionHeightPositivity` | yes |
| `BGW.StableTrees.ae_excursionHeight_scale` | `BGW.StableTrees.ExcursionHeightScaling` | yes |
| `BGW.StableTrees.ae_excursionHeight_scale_unit` | `BGW.StableTrees.ExcursionHeightUnitScaling` | yes |
| `BGW.StableTrees.ae_prod_excursionHeight_scale` | `BGW.StableTrees.ExcursionHeightUnitScaling` | yes |
| `BGW.StableTrees.ae_maxJump_eq_zero_levyExcLaw_two` | `BGW.StableTrees.ExcursionJump` | yes |
| `BGW.StableTrees.ae_maxJump_pos_iff_levyExcLaw` | `BGW.StableTrees.ExcursionJump` | yes |
| `BGW.StableTrees.ae_maxJump_pos_levyExcLaw` | `BGW.StableTrees.ExcursionJump` | yes |
| `BGW.StableTrees.stableDensity_zero_eq_inv_theta_gamma` | `BGW.StableTrees.ExcursionLifetime` | yes |
| `BGW.StableTrees.excursionMeasure_lifetime_density` | `BGW.StableTrees.ExcursionLifetimeDensity` | yes |
| `BGW.StableTrees.lintegral_one_sub_exp_lifetime` | `BGW.StableTrees.ExcursionLifetimeLaplace` | yes |
| `BGW.StableTrees.map_excursionScale_excursionMeasure` | `BGW.StableTrees.ExcursionLifetimeScaling` | yes |
| `BGW.StableTrees.excursionMeasure_lifetime_tail` | `BGW.StableTrees.ExcursionLifetimeTail` | yes |
| `BGW.StableTrees.excursionMeasure_lifetime_tail_scale` | `BGW.StableTrees.ExcursionLifetimeTail` | yes |
| `BGW.StableTrees.N_noFixedJump` | `BGW.StableTrees.ExcursionMarkovConsequences` | yes |
| `BGW.StableTrees.excursion_markov_integral` | `BGW.StableTrees.ExcursionMarkovConsequences` | yes |
| `BGW.StableTrees.excursion_remainingLifetime_lintegral` | `BGW.StableTrees.ExcursionMarkovConsequences` | yes |
| `BGW.StableTrees.futureFrom` | `BGW.StableTrees.ExcursionMarkovKernel` | yes |
| `BGW.StableTrees.isMarkovKernel_killedStableKernel` | `BGW.StableTrees.ExcursionMarkovKernel` | yes |
| `BGW.StableTrees.killedPath` | `BGW.StableTrees.ExcursionMarkovKernel` | yes |
| `BGW.StableTrees.killedStableKernel` | `BGW.StableTrees.ExcursionMarkovKernel` | yes |
| `BGW.StableTrees.killedStableKernel_apply` | `BGW.StableTrees.ExcursionMarkovKernel` | yes |
| `BGW.StableTrees.killedStableKernel_zero` | `BGW.StableTrees.ExcursionMarkovKernel` | yes |
| `BGW.StableTrees.excursion_markov_lintegral` | `BGW.StableTrees.ExcursionMarkovProof` | yes |
| `BGW.StableTrees.excursionMeasure` | `BGW.StableTrees.ExcursionMeasureBasic` | yes |
| `BGW.StableTrees.excursionMeasure_lifetime_slab_lt_top` | `BGW.StableTrees.ExcursionMeasureBasic` | yes |
| `BGW.StableTrees.sigmaFinite_excursionMeasure` | `BGW.StableTrees.ExcursionMeasureBasic` | yes |
| `BGW.StableTrees.excursionCounts_poisson_independent` | `BGW.StableTrees.ExcursionMeasureCounts` | yes |
| `BGW.StableTrees.excursionCounts_poisson_independent_pointMeasure` | `BGW.StableTrees.ExcursionMeasureCounts` | yes |
| `BGW.StableTrees.lintegral_pointMeasure_eq_prod` | `BGW.StableTrees.ExcursionMeasureIntensity` | yes |
| `BGW.StableTrees.ae_excursionMeasure_support` | `BGW.StableTrees.ExcursionMeasureSupport` | yes |
| `BGW.StableTrees.ae_excursionMeasure_of_ae_jumpExcursion` | `BGW.StableTrees.ExcursionMeasureSupportTransfer` | yes |
| `BGW.StableTrees.lintegral_windowMark_eq` | `BGW.StableTrees.ExcursionMeasureWindow` | yes |
| `BGW.StableTrees.BrownianIdentification.rootedMeasuredGHSpace_sqrt_two_smul` | `BGW.StableTrees.FiniteVarianceContour` | yes |
| `BGW.StableTrees.BrownianIdentification.stableTreeLaw_two` | `BGW.StableTrees.FiniteVarianceContour` | yes |
| `BGW.StableTrees.ExactContour.finiteVarianceNorming_div` | `BGW.StableTrees.FiniteVarianceContour` | yes |
| `BGW.StableTrees.ExactContour.finiteVarianceNorming_eq` | `BGW.StableTrees.FiniteVarianceContour` | yes |
| `BGW.StableTrees.ExactContour.heightContourPath_const_mul` | `BGW.StableTrees.FiniteVarianceContour` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactContour_finiteVariance` | `BGW.StableTrees.FiniteVarianceContour` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightContour_finiteVariance` | `BGW.StableTrees.FiniteVarianceContour` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightContour_finiteVariance_stable` | `BGW.StableTrees.FiniteVarianceContour` | yes |
| `BGW.StableTrees.ExactContour.treeContourPath_finiteVariance_paper` | `BGW.StableTrees.FiniteVarianceContour` | yes |
| `BGW.StableTrees.ForestContour.dist_forestContourPath_forestHeightPath` | `BGW.StableTrees.ForestContour` | yes |
| `BGW.StableTrees.Admissible` | `BGW.StableTrees.ForestLocalLimitDefs` | yes |
| `BGW.StableTrees.forestTailLimit_uniform_fullRange` | `BGW.StableTrees.ForestLocalLimitTail` | yes |
| `BGW.StableTrees.ForestTriple.forestTripleLaw` | `BGW.StableTrees.ForestTriple` | yes |
| `BGW.StableTrees.ForestTriple.forestTripleLaw_map_pair` | `BGW.StableTrees.ForestTriple` | yes |
| `BGW.StableTrees.ForestTriple.forestTripleLimit` | `BGW.StableTrees.ForestTriple` | yes |
| `BGW.StableTrees.ForestTriple.forestTripleLimit_eq_map_stableProcessLaw` | `BGW.StableTrees.ForestTriple` | yes |
| `BGW.StableTrees.ForestTriple.forestTriplePath` | `BGW.StableTrees.ForestTriple` | yes |
| `BGW.StableTrees.ForestTriple.tendsto_forestTripleLaw` | `BGW.StableTrees.ForestTriple` | yes |
| `BGW.StableTrees.ForestTriple.continuous_tripleVec` | `BGW.StableTrees.ForestTripleVector` | yes |
| `BGW.StableTrees.ForestTriple.forestTripleVecLimit_eq` | `BGW.StableTrees.ForestTripleVector` | yes |
| `BGW.StableTrees.ForestTriple.tendsto_forestTripleVecLaw` | `BGW.StableTrees.ForestTripleVector` | yes |
| `BGW.StableTrees.ae_evalEnd_pos_tailPrefix` | `BGW.StableTrees.GammaIdentity` | yes |
| `BGW.StableTrees.evalEnd` | `BGW.StableTrees.GammaIdentity` | yes |
| `BGW.StableTrees.excursionTail_size_tail` | `BGW.StableTrees.GammaIdentity` | yes |
| `BGW.StableTrees.gamma_identity_path` | `BGW.StableTrees.GammaIdentity` | yes |
| `BGW.StableTrees.integral_gammaA_tail_eq_one` | `BGW.StableTrees.GammaIdentity` | yes |
| `BGW.StableTrees.levyExcLaw_prefix_eq_withDensity_tail` | `BGW.StableTrees.GammaIdentity` | yes |
| `BGW.StableTrees.lintegral_gamma_identity_path` | `BGW.StableTrees.GammaIdentity` | yes |
| `BGW.StableTrees.exists_heightApprox_tendstoInMeasure_excursion` | `BGW.StableTrees.HeightBridgesExcursionLimit` | yes |
| `BGW.StableTrees.exists_heightApprox_tendstoInMeasure_unit` | `BGW.StableTrees.HeightBridgesExcursionLimit` | yes |
| `BGW.StableTrees.ae_heightPrefix_eval` | `BGW.StableTrees.HeightContinuity` | yes |
| `BGW.StableTrees.ae_heightPrefix_restrict_all` | `BGW.StableTrees.HeightContinuity` | yes |
| `BGW.StableTrees.map_heightPrefix_pair` | `BGW.StableTrees.HeightContinuity` | yes |
| `BGW.StableTrees.continuous_heightLoc` | `BGW.StableTrees.HeightContinuityBasic` | yes |
| `BGW.StableTrees.heightLoc` | `BGW.StableTrees.HeightContinuityBasic` | yes |
| `BGW.StableTrees.heightPrefix` | `BGW.StableTrees.HeightContinuityBasic` | yes |
| `BGW.StableTrees.ae_heightLoc_locallyHolder` | `BGW.StableTrees.HeightContinuityHolder` | yes |
| `BGW.StableTrees.ae_exists_continuous_height` | `BGW.StableTrees.HeightContinuityKolmogorov` | yes |
| `BGW.StableTrees.ae_heightLoc_eq_height` | `BGW.StableTrees.HeightContinuityKolmogorov` | yes |
| `BGW.StableTrees.measurable_heightPrefix` | `BGW.StableTrees.HeightContinuityMeasurable` | yes |
| `BGW.StableTrees.height_increment_moment_bound` | `BGW.StableTrees.HeightContinuityMoments` | yes |
| `BGW.StableTrees.height` | `BGW.StableTrees.HeightProcessBasic` | yes |
| `BGW.StableTrees.heightApprox` | `BGW.StableTrees.HeightProcessBasic` | yes |
| `BGW.StableTrees.measurable_height_prefix` | `BGW.StableTrees.HeightProcessBasic` | yes |
| `BGW.StableTrees.ae_height_zero_iff` | `BGW.StableTrees.HeightProcessConcentration` | yes |
| `BGW.StableTrees.ae_heightRaw_eq` | `BGW.StableTrees.HeightProcessIdentification` | yes |
| `BGW.StableTrees.ae_tendsto_heightApprox_supEps` | `BGW.StableTrees.HeightProcessIdentification` | yes |
| `BGW.StableTrees.heightApprox_tendstoInMeasure` | `BGW.StableTrees.HeightProcessIdentification` | yes |
| `BGW.StableTrees.ae_height_two` | `BGW.StableTrees.HeightProcessTwo` | yes |
| `BGW.StableTrees.IndexOne.isIndexOneStepLaw_stepLaw` | `BGW.StableTrees.IndexOne.Bridge` | yes |
| `BGW.StableTrees.IndexOne.IsStableOneLaw.unique` | `BGW.StableTrees.IndexOne.CharFun` | yes |
| `BGW.StableTrees.IndexOne.charFun_of_isStableOneLaw` | `BGW.StableTrees.IndexOne.CharFun` | yes |
| `BGW.StableTrees.IndexOne.IsIndexOneStepLaw` | `BGW.StableTrees.IndexOne.Defs` | yes |
| `BGW.StableTrees.IndexOne.IsStableOneAttracted` | `BGW.StableTrees.IndexOne.Defs` | yes |
| `BGW.StableTrees.IndexOne.truncCentering` | `BGW.StableTrees.IndexOne.Defs` | yes |
| `BGW.StableTrees.IndexOne.truncMean` | `BGW.StableTrees.IndexOne.Defs` | yes |
| `BGW.StableTrees.IndexOne.isStableOneLaw_iff` | `BGW.StableTrees.IndexOne.Existence` | yes |
| `BGW.StableTrees.IndexOne.isStableOneLaw_stableLawOne` | `BGW.StableTrees.IndexOne.Existence` | yes |
| `BGW.StableTrees.IndexOne.tendsto_compoundPoissonShift_levyOne_stableLawOne` | `BGW.StableTrees.IndexOne.Existence` | yes |
| `BGW.StableTrees.IndexOne.integral_levyKernel` | `BGW.StableTrees.IndexOne.Kernel` | yes |
| `BGW.StableTrees.IndexOne.IsStableOneLaw` | `BGW.StableTrees.IndexOne.LawDefs` | yes |
| `BGW.StableTrees.IndexOne.stableLawOne` | `BGW.StableTrees.IndexOne.LawDefs` | yes |
| `BGW.StableTrees.IndexOne.stableOneCF` | `BGW.StableTrees.IndexOne.LawDefs` | yes |
| `BGW.StableTrees.IndexOne.isStableOneAttracted` | `BGW.StableTrees.IndexOne.Limit` | yes |
| `BGW.StableTrees.IndexOne.tendsto_pi_sum_truncCentering` | `BGW.StableTrees.IndexOne.Limit` | yes |
| `BGW.StableTrees.IndexOne.tendsto_truncCentering` | `BGW.StableTrees.IndexOne.Limit` | yes |
| `BGW.StableTrees.IndexOne.tendsto_mul_tail_tailQuantile` | `BGW.StableTrees.IndexOne.Tail` | yes |
| `BGW.StableTrees.IndexOne.indexOneWitness` | `BGW.StableTrees.IndexOne.Witness` | yes |
| `BGW.StableTrees.IndexOne.indexOneWitness_isIndexOneStepLaw` | `BGW.StableTrees.IndexOne.Witness` | yes |
| `BGW.StableTrees.excLaw` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.excLaw_height_endpoints_pos` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.excLaw_height_eq_path_two` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.excLaw_map_fst` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.excursionPair` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.gamma_identity` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.lintegral_gamma_identity` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.map_restrictPair_excLaw` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.pairStretch` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.tailExcLaw` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.tailExcLaw_eq_mixture` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.tailExcLaw_map_fst` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.tailExcLaw_map_restrictPair` | `BGW.StableTrees.JointExcursion` | yes |
| `BGW.StableTrees.continuousOn_gammaA` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.continuousOn_qKernel` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.continuousOn_sizeTailKernel` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.gammaA` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.gammaA_mul_sizeTail` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.gammaA_nonneg` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.measurable_gammaA` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.passageLaw_eq_qKernel` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.qKernel` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.qKernel_eq_kendallKernel` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.qKernel_one_lipschitzOn` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.sizeTailKernel` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.sizeTailKernelENN` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.sizeTailKernel_eq_integral` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.sizeTailKernel_lipschitz` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.sizeTailKernel_pos` | `BGW.StableTrees.KendallAdapter` | yes |
| `BGW.StableTrees.Marchal.LTree.G` | `BGW.StableTrees.MarchalChainBasic` | yes |
| `BGW.StableTrees.Marchal.LTree.m` | `BGW.StableTrees.MarchalChainBasic` | yes |
| `BGW.StableTrees.ae_excursionPointMeasure_counting` | `BGW.StableTrees.MarkedExcursionsBasic` | yes |
| `BGW.StableTrees.excursionPointMeasure` | `BGW.StableTrees.MarkedExcursionsBasic` | yes |
| `BGW.StableTrees.isTimeSimpleLevy_of_ae_eq_excursionPointMeasure` | `BGW.StableTrees.MarkedExcursionsMarkov` | yes |
| `BGW.StableTrees.exists_measurable_modification_excursionPointMeasure` | `BGW.StableTrees.MarkedExcursionsMeasurable` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightContourLaw_of_attracted` | `BGW.StableTrees.NonmonotoneNorming` | yes |
| `BGW.StableTrees.ExactContour.tendsto_exactHeightLibContourLaw_of_attracted` | `BGW.StableTrees.NonmonotoneNorming` | yes |
| `BGW.StableTrees.ForestTriple.tendsto_forestTripleLaw_of_attracted` | `BGW.StableTrees.NonmonotoneNorming` | yes |
| `BGW.StableTrees.ForestTriple.tendsto_forestTripleVecLaw_of_attracted` | `BGW.StableTrees.NonmonotoneNorming` | yes |
| `BGW.StableTrees.TailPair.tendsto_tailPairLaw_of_attracted` | `BGW.StableTrees.NonmonotoneNorming` | yes |
| `BGW.StableTrees.isCritical_iff_offspringMean_eq_one` | `BGW.StableTrees.OffspringMean` | yes |
| `BGW.StableTrees.PathTail.dist_treePrefixPath_closed_le` | `BGW.StableTrees.PathTail` | yes |
| `BGW.StableTrees.PathTail.treeIncrementSeq` | `BGW.StableTrees.PathTailDefs` | yes |
| `BGW.StableTrees.PathTail.treePrefixPath` | `BGW.StableTrees.PathTailDefs` | yes |
| `BGW.StableTrees.IsRealStableAttracted` | `BGW.StableTrees.RealAttraction` | yes |
| `BGW.StableTrees.IsRealStableAttracted.tendsto_norming_ratio` | `BGW.StableTrees.RealAttraction` | yes |
| `BGW.StableTrees.reflectedFrom` | `BGW.StableTrees.ReflectedRestart` | yes |
| `BGW.StableTrees.reflectedFrom_restart` | `BGW.StableTrees.ReflectedRestart` | yes |
| `BGW.StableTrees.reflectedFrom_restart_shiftAt` | `BGW.StableTrees.ReflectedRestart` | yes |
| `BGW.StableTrees.Scalar.continuous_stableDensity` | `BGW.StableTrees.Scalar.Density` | yes |
| `BGW.StableTrees.Scalar.exists_stableDensity_le` | `BGW.StableTrees.Scalar.Density` | yes |
| `BGW.StableTrees.Scalar.lipschitzWith_stableDensity` | `BGW.StableTrees.Scalar.Density` | yes |
| `BGW.StableTrees.Scalar.stableDensity_zero` | `BGW.StableTrees.Scalar.Density` | yes |
| `BGW.StableTrees.Scalar.stableDensity_zero_pos` | `BGW.StableTrees.Scalar.Density` | yes |
| `BGW.StableTrees.Scalar.charFun_withDensity_stableDensity` | `BGW.StableTrees.Scalar.DensityLaw` | yes |
| `BGW.StableTrees.Scalar.charFun_withDensity_stableDensity_of_index` | `BGW.StableTrees.Scalar.DensityLawAnalytic` | yes |
| `BGW.StableTrees.Scalar.integrable_stableDensity_of_index` | `BGW.StableTrees.Scalar.DensityLawAnalytic` | yes |
| `BGW.StableTrees.Scalar.integral_stableDensity_of_index` | `BGW.StableTrees.Scalar.DensityLawAnalytic` | yes |
| `BGW.StableTrees.Scalar.limitLaw_eq_withDensity_of_index` | `BGW.StableTrees.Scalar.DensityLawAnalytic` | yes |
| `BGW.StableTrees.Scalar.stableDensity_nonneg_of_index` | `BGW.StableTrees.Scalar.DensityNonneg` | yes |
| `BGW.StableTrees.stableDensity_pos` | `BGW.StableTrees.Scalar.DensityPositive` | yes |
| `BGW.StableTrees.differentiable_stableDensity` | `BGW.StableTrees.Scalar.StableDensityBounds` | yes |
| `BGW.StableTrees.exists_abs_mul_deriv_stableDensity_le` | `BGW.StableTrees.Scalar.StableDensityBounds` | yes |
| `BGW.StableTrees.exists_abs_mul_stableDensity_le` | `BGW.StableTrees.Scalar.StableDensityBounds` | yes |
| `BGW.StableTrees.gammaA_pos` | `BGW.StableTrees.Scalar.StableDensityPos` | yes |
| `BGW.StableTrees.ae_endpoints_reverseBridge` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.ae_reverseBridge_reverseBridge` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.eq_stableBridgeLaw_iff` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.exists_ne_stableBridgeLaw_same_prefixes` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.integral_bridgePrefixWeight_stableProcessLaw` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.integral_restrict_stableBridgeLaw` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.map_reverseBridge_stableBridgeLaw` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.stableBridgeLaw_ae_continuousAt` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.stableBridgeLaw_ae_leftLim_eq` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.stableBridgeLaw_unique` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.stableBridgeLaw_unique_of_endpoints` | `BGW.StableTrees.StableBridgeClosed` | yes |
| `BGW.StableTrees.stableBridgeLaw_ae_continuousAt_vervaatD` | `BGW.StableTrees.StableBridgeMinimum` | yes |
| `BGW.StableTrees.stableBridgeLaw_ae_existsUnique_continuous_minimizer` | `BGW.StableTrees.StableBridgeMinimum` | yes |
| `BGW.StableTrees.stableBridgeLaw_ae_iInf_neg` | `BGW.StableTrees.StableBridgeMinimum` | yes |
| `BGW.StableTrees.stableBridgeLaw_ae_minimum` | `BGW.StableTrees.StableBridgeMinimum` | yes |
| `BGW.StableTrees.stableBridgeLaw_ae_prefix_unique_continuous_minimum` | `BGW.StableTrees.StableBridgeMinimum` | yes |
| `BGW.StableTrees.stableBridgeLaw_ae_vervaatD_pos` | `BGW.StableTrees.StableBridgeMinimum` | yes |
| `BGW.StableTrees.stableBridgeLaw_ae_vervaat_endpoints` | `BGW.StableTrees.StableBridgeMinimum` | yes |
| `BGW.StableTrees.map_vervaatTime_stableBridgeLaw` | `BGW.StableTrees.StableBridgeUniformMinimum` | yes |
| `BGW.StableTrees.stableBridgeLaw_vervaatTime_le` | `BGW.StableTrees.StableBridgeUniformMinimum` | yes |
| `BGW.StableTrees.bridge_gridIncr_cyclic` | `BGW.StableTrees.StableBridgeUniformMinimumGrid` | yes |
| `BGW.StableTrees.IsStableLevyLaw.ae_regular_after_jumps` | `BGW.StableTrees.StableContinuousMinimum` | yes |
| `BGW.StableTrees.IsStableLevyLaw.ae_unique_continuous_minimum` | `BGW.StableTrees.StableContinuousMinimum` | yes |
| `BGW.StableTrees.stableProcessLaw_ae_unique_continuous_minimum` | `BGW.StableTrees.StableContinuousMinimum` | yes |
| `BGW.StableTrees.ae_isExcursionInterval_iff` | `BGW.StableTrees.StableExcursionSupport` | yes |
| `BGW.StableTrees.ae_pos_set_eq_iUnion_jump_intervals` | `BGW.StableTrees.StableExcursionSupport` | yes |
| `BGW.StableTrees.ae_creeping_down_stableLocalLaw` | `BGW.StableTrees.StableFirstPassage` | yes |
| `BGW.StableTrees.ae_runningInf_continuous_antitone_tendsto` | `BGW.StableTrees.StableFirstPassage` | yes |
| `BGW.StableTrees.ae_strictPassageBelow_ne_top` | `BGW.StableTrees.StableFirstPassage` | yes |
| `BGW.StableTrees.integral_exp_neg_strictPassageBelow` | `BGW.StableTrees.StableFirstPassage` | yes |
| `BGW.StableTrees.lintegral_exp_neg_firstPassageBelow` | `BGW.StableTrees.StableFirstPassage` | yes |
| `BGW.StableTrees.runningInfLoc` | `BGW.StableTrees.StableFirstPassagePath` | yes |
| `BGW.StableTrees.integral_passageLaw_eq_kendall` | `BGW.StableTrees.StableKendall` | yes |
| `BGW.StableTrees.kendall` | `BGW.StableTrees.StableKendall` | yes |
| `BGW.StableTrees.lintegral_kendallKernel` | `BGW.StableTrees.StableKendall` | yes |
| `BGW.StableTrees.charFun_stableLaw` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.eq_stableLaw_of_laplace` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.integral_exp_neg_mul_stableLaw` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.integral_exp_neg_mul_stableLawAt` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.integral_stableDensity` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.integral_stableDensityAt_mul` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.stableDensityAt` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.stableDensity_nonneg` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.stableLaw` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.stableLawAt` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.stableLawAt_conv` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.stableLawAt_eq_withDensity` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.stableLaw_eq_withDensity` | `BGW.StableTrees.StableLaw` | yes |
| `BGW.StableTrees.stableLaw_eq_of_laplace` | `BGW.StableTrees.StableLawAnalytic` | yes |
| `BGW.StableTrees.tendsto_compoundPoissonShift_levyPow_stableLaw` | `BGW.StableTrees.StableLawAnalytic` | yes |
| `BGW.StableTrees.exists_stableDomain` | `BGW.StableTrees.StableLawAttraction` | yes |
| `BGW.StableTrees.IsStableLevyLaw` | `BGW.StableTrees.StableLevyLaw` | yes |
| `BGW.StableTrees.IsStableLevyLaw.ae_continuousAt` | `BGW.StableTrees.StableLevyLaw` | yes |
| `BGW.StableTrees.IsStableLevyLaw.map_increments` | `BGW.StableTrees.StableLevyLaw` | yes |
| `BGW.StableTrees.IsStableLevyLaw.map_restrict` | `BGW.StableTrees.StableLevyLaw` | yes |
| `BGW.StableTrees.IsStableLevyLaw.map_timeSpaceScale` | `BGW.StableTrees.StableLevyLaw` | yes |
| `BGW.StableTrees.IsStableLevyLaw.unique` | `BGW.StableTrees.StableLevyLaw` | yes |
| `BGW.StableTrees.ae_leftLim_le_stableLocalLaw` | `BGW.StableTrees.StableLocalLaw` | yes |
| `BGW.StableTrees.eq_stableLocalLaw_iff` | `BGW.StableTrees.StableLocalLaw` | yes |
| `BGW.StableTrees.map_eval_stableLocalLaw` | `BGW.StableTrees.StableLocalLaw` | yes |
| `BGW.StableTrees.map_restrict_stableLocalLaw` | `BGW.StableTrees.StableLocalLaw` | yes |
| `BGW.StableTrees.stableLocalLaw` | `BGW.StableTrees.StableLocalLaw` | yes |
| `BGW.StableTrees.condExp_shift_stableLocalLaw` | `BGW.StableTrees.StableLocalMarkov` | yes |
| `BGW.StableTrees.indep_filtration_shift_stableLocalLaw` | `BGW.StableTrees.StableLocalMarkov` | yes |
| `BGW.StableTrees.map_shift_stableLocalLaw` | `BGW.StableTrees.StableLocalMarkov` | yes |
| `BGW.StableTrees.measure_zeroOne_filtration_zero` | `BGW.StableTrees.StableLocalMarkov` | yes |
| `BGW.StableTrees.ae_isCadlag_monotone_passage` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.ae_localTime_passageTime` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.ae_localTime_spec` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.ae_tendsto_passageTime_atTop` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.eq_passageLaw_of_integral_exp_neg` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.firstPassageBelow_eq_inverseLocalTime` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.integral_exp_neg_passageLaw` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.localTime` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.map_passageIncrement` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.measure_inter_passageIncrement` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.passageLaw` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.passageTime` | `BGW.StableTrees.StablePassageSubordinator` | yes |
| `BGW.StableTrees.firstPassage_map_increments` | `BGW.StableTrees.StablePassageSubordinatorIncrements` | yes |
| `BGW.StableTrees.ae_runningInf_const_off_zeroSet` | `BGW.StableTrees.StablePassageSubordinatorStieltjes` | yes |
| `BGW.StableTrees.ae_forall_exists_pos_jump` | `BGW.StableTrees.StablePositiveJumps` | yes |
| `BGW.StableTrees.integral_stableDensity_neg_Ioi` | `BGW.StableTrees.StablePositivity` | yes |
| `BGW.StableTrees.stableLawAt_Iio_zero` | `BGW.StableTrees.StablePositivity` | yes |
| `BGW.StableTrees.stableLaw_Iio_zero` | `BGW.StableTrees.StablePositivity` | yes |
| `BGW.StableTrees.stableLaw_Ioi_zero` | `BGW.StableTrees.StablePositivity` | yes |
| `BGW.StableTrees.stableLaw_singleton_zero` | `BGW.StableTrees.StablePositivity` | yes |
| `BGW.StableTrees.Attraction.IsStableAttracted.tendsto_stepPathLaw` | `BGW.StableTrees.StableProcessAttraction` | yes |
| `BGW.StableTrees.StableDomain.tendsto_stepPathLaw` | `BGW.StableTrees.StableProcessAttraction` | yes |
| `BGW.StableTrees.coe_stableProcessLaw_two` | `BGW.StableTrees.StableProcessBrownian` | yes |
| `BGW.StableTrees.stableProcessLaw_two` | `BGW.StableTrees.StableProcessBrownian` | yes |
| `BGW.StableTrees.tendsto_stepPathLaw_wienerD_of_finiteVariance` | `BGW.StableTrees.StableProcessBrownian` | yes |
| `BGW.StableTrees.IsRealStableAttracted.tendsto_norming_floor_ratio` | `BGW.StableTrees.StableProcessCompactness` | yes |
| `BGW.StableTrees.IsRealStableAttracted.tendsto_stepPathLaw` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.IsRealStableAttracted.tendsto_stepPathLaw_subseq` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.ae_continuousAt_stableProcessLaw` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.ae_eval_zero_stableProcessLaw` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.eq_stableProcessLaw_iff` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.existsUnique_isStableLevyLaw` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.exists_isStableLevyLaw` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.isStableLevyLaw_stableProcessLaw` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.map_eval_stableProcessLaw` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.map_restrict_stableProcessLaw` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.stableProcessLaw` | `BGW.StableTrees.StableProcessLaw` | yes |
| `BGW.StableTrees.stableProcessLaw_scaling` | `BGW.StableTrees.StableProcessMarkov` | yes |
| `BGW.StableTrees.stableProcessLaw_simpleMarkov` | `BGW.StableTrees.StableProcessMarkov` | yes |
| `BGW.StableTrees.ae_leftLim_le_stableProcessLaw` | `BGW.StableTrees.StableProcessNoNegativeJumps` | yes |
| `BGW.StableTrees.map_reverseIncrements_stableProcessLaw` | `BGW.StableTrees.StableProcessReversal` | yes |
| `BGW.StableTrees.ae_regular_both_shiftAt_stableLocalLaw` | `BGW.StableTrees.StableRegularity` | yes |
| `BGW.StableTrees.ae_regular_both_stableLocalLaw` | `BGW.StableTrees.StableRegularity` | yes |
| `BGW.StableTrees.ae_strictPassage_zero_stableLocalLaw` | `BGW.StableTrees.StableRegularity` | yes |
| `BGW.StableTrees.condExp_shiftAt_of_ae_lt_top` | `BGW.StableTrees.StableStrongMarkov` | yes |
| `BGW.StableTrees.integral_shiftAt_mul_past` | `BGW.StableTrees.StableStrongMarkov` | yes |
| `BGW.StableTrees.map_shiftAt_restrict_stableLocalLaw` | `BGW.StableTrees.StableStrongMarkov` | yes |
| `BGW.StableTrees.IsStableLevyLaw.ae_existsUnique_generalizedMinimizer` | `BGW.StableTrees.StableUniqueMinimum` | yes |
| `BGW.StableTrees.IsStableLevyLaw.ae_existsUnique_windowMinimizer` | `BGW.StableTrees.StableUniqueMinimum` | yes |
| `BGW.StableTrees.stableProcessLaw_ae_existsUnique_generalizedMinimizer` | `BGW.StableTrees.StableUniqueMinimum` | yes |
| `BGW.StableTrees.straddleEnd` | `BGW.StableTrees.StraddlingExcursionBasic` | yes |
| `BGW.StableTrees.straddleLaw` | `BGW.StableTrees.StraddlingExcursionBasic` | yes |
| `BGW.StableTrees.straddleLife` | `BGW.StableTrees.StraddlingExcursionBasic` | yes |
| `BGW.StableTrees.straddleStart` | `BGW.StableTrees.StraddlingExcursionBasic` | yes |
| `BGW.StableTrees.straddlingExcursion` | `BGW.StableTrees.StraddlingExcursionBasic` | yes |
| `BGW.StableTrees.indepFun_straddle_age_shape` | `BGW.StableTrees.StraddlingExcursionLaw` | yes |
| `BGW.StableTrees.isProbabilityMeasure_straddleLaw` | `BGW.StableTrees.StraddlingExcursionLaw` | yes |
| `BGW.StableTrees.map_normalize_straddling_eq_unitExcursionLaw` | `BGW.StableTrees.StraddlingExcursionLaw` | yes |
| `BGW.StableTrees.map_straddling_restrict_eq_levyExcLaw` | `BGW.StableTrees.StraddlingExcursionLaw` | yes |
| `BGW.StableTrees.ae_heightLoc_straddle_endpoints` | `BGW.StableTrees.StraddlingHeight` | yes |
| `BGW.StableTrees.ae_heightLoc_straddling` | `BGW.StableTrees.StraddlingHeight` | yes |
| `BGW.StableTrees.map_straddleHeightData_eq_prod` | `BGW.StableTrees.StraddlingHeight` | yes |
| `BGW.StableTrees.map_straddleHeight_eq_excLaw` | `BGW.StableTrees.StraddlingHeight` | yes |
| `BGW.StableTrees.straddleHeightPath` | `BGW.StableTrees.StraddlingHeight` | yes |
| `BGW.StableTrees.supEps` | `BGW.StableTrees.SupremumLocalTimeIdentBasic` | yes |
| `BGW.StableTrees.supLocalTime` | `BGW.StableTrees.SupremumLocalTimeIdentBasic` | yes |
| `BGW.StableTrees.TailPair.tendsto_tailPairLaw` | `BGW.StableTrees.TailPair` | yes |
| `BGW.StableTrees.TailPair.abs_extractedHeight_sub_le` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.TailPair.ae_excursionHeight_firstLongMark` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.TailPair.map_firstLongMark_excursionPair` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.TailPair.map_offspringSeqLaw_firstLongTree` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.TailPair.tailPairLaw` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.TailPair.tailPairLaw_map_fst` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.TailPair.treeHeightPath` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.TailPair.treeHeightPath_blockLF` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.TailPair.treeHeightPath_eq_zero` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.TailPair.treePairPath` | `BGW.StableTrees.TailPairBasic` | yes |
| `BGW.StableTrees.levyExcLaw_noFixedJump` | `BGW.StableTrees.UnitExcursionDensity` | yes |
| `BGW.StableTrees.levyExcLaw_prefix_density` | `BGW.StableTrees.UnitExcursionDensity` | yes |
| `BGW.StableTrees.lintegral_unitPrefix_eq` | `BGW.StableTrees.UnitExcursionDensity` | yes |
| `BGW.StableTrees.NoFixedJumpUnit` | `BGW.StableTrees.UnitExcursionDensityGoodTimes` | yes |
| `BGW.StableTrees.exists_goodTimes_unit` | `BGW.StableTrees.UnitExcursionDensityGoodTimes` | yes |
| `BGW.StableTrees.excursionTail_density_continuousAt_one` | `BGW.StableTrees.UnitExcursionDensityTailContinuity` | yes |
| `BGW.StableTrees.levyExcLaw_endpoints_pos` | `BGW.StableTrees.UnitExcursionLaw` | yes |
| `BGW.StableTrees.ae_lifetime_unitExcursionLaw` | `BGW.StableTrees.UnitExcursionLawBasic` | yes |
| `BGW.StableTrees.excursionAt` | `BGW.StableTrees.UnitExcursionLawBasic` | yes |
| `BGW.StableTrees.isProbabilityMeasure_unitExcursionMeasure` | `BGW.StableTrees.UnitExcursionLawBasic` | yes |
| `BGW.StableTrees.levyExcLaw` | `BGW.StableTrees.UnitExcursionLawBasic` | yes |
| `BGW.StableTrees.lifetimeDensity` | `BGW.StableTrees.UnitExcursionLawBasic` | yes |
| `BGW.StableTrees.tailExcursionLaw` | `BGW.StableTrees.UnitExcursionLawBasic` | yes |
| `BGW.StableTrees.unitExcursionLaw` | `BGW.StableTrees.UnitExcursionLawBasic` | yes |
| `BGW.StableTrees.excursionMeasure_unique_of_scaling` | `BGW.StableTrees.UnitExcursionLawJoint` | yes |
| `BGW.StableTrees.normalize_tail_independent_of_threshold` | `BGW.StableTrees.UnitExcursionLawJoint` | yes |
| `BGW.StableTrees.excursionMeasure_eq_lifetime_mixture` | `BGW.StableTrees.UnitExcursionLawMixture` | yes |
| `BGW.StableTrees.lintegral_excursionMeasure_eq_mixture` | `BGW.StableTrees.UnitExcursionLawMixture` | yes |
| `BGW.StableTrees.setLIntegral_excursionMeasure_eq_mixture` | `BGW.StableTrees.UnitExcursionLawMixture` | yes |
| `BGW.StableTrees.tailExcursionLaw_eq_mixture` | `BGW.StableTrees.UnitExcursionLawMixture` | yes |
| `BGW.StableTrees.tailLevyExcLaw_eq_mixture` | `BGW.StableTrees.UnitExcursionLawMixture` | yes |
| `BGW.StableTrees.ae_tailExcursionLaw_support` | `BGW.StableTrees.UnitExcursionLawSupport` | yes |
| `BGW.StableTrees.ae_unitExcursionLaw_positive` | `BGW.StableTrees.UnitExcursionLawSupport` | yes |
| `BGW.StableTrees.ForestContour.unpadded_contour_error_tendstoInMeasure` | `BGW.StableTrees.UnpaddedContour` | yes |
| `BGW.StableTrees.ForestContour.ae_tendsto_unpaddedStart` | `BGW.StableTrees.UnpaddedContourClock` | yes |
| `BGW.StableTrees.ForestContour.forestContourUnpadded` | `BGW.StableTrees.UnpaddedContourClock` | yes |
| `BGW.StableTrees.VervaatIto.DiscreteWitness.B` | `BGW.StableTrees.VervaatIto` | yes |
| `BGW.StableTrees.VervaatIto.DiscreteWitness.h` | `BGW.StableTrees.VervaatIto` | yes |
| `BGW.StableTrees.VervaatIto.ae_vervaatImage_terminal_zero` | `BGW.StableTrees.VervaatIto` | yes |
| `BGW.StableTrees.VervaatIto.eq_of_restrict_eq_of_terminal_zero` | `BGW.StableTrees.VervaatIto` | yes |
| `BGW.StableTrees.VervaatIto.exists_discreteWitness` | `BGW.StableTrees.VervaatIto` | yes |
| `BGW.StableTrees.VervaatIto.map_vervaatD_stableBridgeLaw` | `BGW.StableTrees.VervaatIto` | yes |
| `BGW.StableTrees.VervaatIto.restrictLaw_vervaatImage_eq_unitPrefix` | `BGW.StableTrees.VervaatIto` | yes |
| `BGW.StableTrees.VervaatIto.tendsto_exactWalkLaw_vervaatImage` | `BGW.StableTrees.VervaatIto` | yes |
| `BGW.StableTrees.VervaatIto.tendsto_walkBridgeLaw` | `BGW.StableTrees.VervaatIto` | yes |
| `BGW.StableTrees.VervaatIto.vervaatImage_eq_levyExcLaw` | `BGW.StableTrees.VervaatIto` | yes |

## `BGW.Tree`

| Declaration | Supported import | In `import BGW` |
| --- | --- | --- |
| `BGW.PlaneForest` | `BGW.Tree` | yes |
| `BGW.PlaneTree` | `BGW.Tree` | yes |
| `BGW.PlaneTree.children_node` | `BGW.Tree` | yes |
| `BGW.PlaneTree.fold` | `BGW.Tree` | yes |
| `BGW.PlaneTree.fold_node` | `BGW.Tree` | yes |
| `BGW.PlaneTree.induction_on` | `BGW.Tree` | yes |
| `BGW.PlaneTree.node_children` | `BGW.Tree` | yes |
| `BGW.PlaneTree.node_inj` | `BGW.Tree` | yes |
| `BGW.PlaneTree.size_pos` | `BGW.Tree` | yes |
| `BGW.PlaneForest.breadthFirstIncrements` | `BGW.Tree.BreadthFirst.Basic` | yes |
| `BGW.PlaneTree.source_width_bound_fails` | `BGW.Tree.BreadthFirst.Basic` | yes |
| `BGW.PlaneTree.sum_breadthFirstIncrements` | `BGW.Tree.BreadthFirst.Basic` | yes |
| `BGW.PlaneTree.treeWidth_le_maxBreadthFirstWalk_add_one` | `BGW.Tree.BreadthFirst.Basic` | yes |
| `BGW.PlaneTree.isTreeExcursion_iff_existsUnique_breadthFirst` | `BGW.Tree.BreadthFirst.Decode` | yes |
| `BGW.PlaneTree.walkWeight_breadthFirstIncrements` | `BGW.Tree.BreadthFirst.Weight` | yes |
| `BGW.PlaneTree.natCast_mul_tsum_weight_size` | `BGW.Tree.CycleLemma` | yes |
| `BGW.PlaneTree.shiftEquiv` | `BGW.Tree.CycleLemma` | yes |
| `BGW.PlaneTree.shiftMap` | `BGW.Tree.CycleLemma` | yes |
| `BGW.exists_unique_rotate_isTreeExcursion` | `BGW.Tree.CycleLemma` | yes |
| `BGW.walkWeight_rotate` | `BGW.Tree.CycleLemma` | yes |
| `BGW.PlaneTree.increments_node` | `BGW.Tree.DFS` | yes |
| `BGW.PlaneTree.maxDegree` | `BGW.Tree.DegreeStatistics` | yes |
| `BGW.PlaneTree.maxDegree_tree_eq_neg_deleted_sum` | `BGW.Tree.DegreeStatistics` | yes |
| `BGW.PlaneTree.secondMaxDegree` | `BGW.Tree.DegreeStatistics` | yes |
| `BGW.IsTreeExcursion` | `BGW.Tree.Excursion` | yes |
| `BGW.PlaneTree.isTreeExcursion_iff_existsUnique` | `BGW.Tree.Excursion` | yes |
| `BGW.PlaneTree.finite_size_eq` | `BGW.Tree.Finite` | yes |
| `BGW.PlaneTree.finite_size_le` | `BGW.Tree.Finite` | yes |
| `BGW.length_eq_of_isForestCode_take` | `BGW.Tree.FirstPassage` | yes |
| `BGW.mem_firstPassageWords_iff` | `BGW.Tree.FirstPassage` | yes |
| `BGW.sum_indicator_firstPassageWords` | `BGW.Tree.FirstPassage` | yes |
| `BGW.tsum_firstPassageWords_walkWeight` | `BGW.Tree.FirstPassage` | yes |
| `BGW.tsum_forestBridgeWords_eq_sum` | `BGW.Tree.FirstPassage` | yes |
| `BGW.walkWeight_append` | `BGW.Tree.FirstPassage` | yes |
| `BGW.PlaneForest.increments_injective` | `BGW.Tree.ForestCycle` | yes |
| `BGW.PlaneForest.isForestCode_iff_existsUnique` | `BGW.Tree.ForestCycle` | yes |
| `BGW.PlaneForest.walkWeight_increments` | `BGW.Tree.ForestCycle` | yes |
| `BGW.exists_first_sum_take_eq` | `BGW.Tree.ForestCycle` | yes |
| `BGW.forestWeight_eq_tsum_codes` | `BGW.Tree.ForestCycle` | yes |
| `BGW.forestWeight_eq_zero_of_lt` | `BGW.Tree.ForestCycle` | yes |
| `BGW.isForestCode_iff_isTreeExcursion_cons` | `BGW.Tree.ForestCycle` | yes |
| `BGW.isForestCode_rotate_iff` | `BGW.Tree.ForestCycle` | yes |
| `BGW.natCast_mul_forestWeight` | `BGW.Tree.ForestCycle` | yes |
| `BGW.ncard_rotate_isForestCode` | `BGW.Tree.ForestCycle` | yes |
| `BGW.PlaneTree.size_graft_of_isLeaf` | `BGW.Tree.Fringe` | yes |
| `BGW.PlaneTree.vertexGraph` | `BGW.Tree.GraphMetric` | yes |
| `BGW.PlaneTree.vertexGraph_connected` | `BGW.Tree.GraphMetric` | yes |
| `BGW.PlaneTree.vertexGraph_dist` | `BGW.Tree.GraphMetric` | yes |
| `BGW.LocallyFinite.FiniteVertices.exists_height_bound` | `BGW.Tree.LocallyFinite` | yes |
| `BGW.LocallyFinite.truncate` | `BGW.Tree.LocallyFinite` | yes |
| `BGW.PlaneTree.equivFiniteVertices` | `BGW.Tree.LocallyFinite` | yes |
| `BGW.PlaneTree.positiveAddress` | `BGW.Tree.LocallyFinite` | yes |
| `BGW.PlaneTree.toLocallyFinite` | `BGW.Tree.LocallyFinite` | yes |
| `BGW.PlaneForest.forestACount` | `BGW.Tree.MarkedCount` | yes |
| `BGW.PlaneForest.forestAWeight` | `BGW.Tree.MarkedCount` | yes |
| `BGW.PlaneForest.forestAWeight_eq_tsum_fin` | `BGW.Tree.MarkedCount` | yes |
| `BGW.PlaneForest.natCast_mul_forestAWeight` | `BGW.Tree.MarkedCount` | yes |
| `BGW.PlaneTree.treeACount` | `BGW.Tree.MarkedCount` | yes |
| `BGW.wordACount` | `BGW.Tree.MarkedCount` | yes |
| `BGW.PlaneTree.length_vertices` | `BGW.Tree.Vertices` | yes |
| `BGW.PlaneTree.mem_vertices_iff` | `BGW.Tree.Vertices` | yes |
| `BGW.PlaneTree.nodup_vertices` | `BGW.Tree.Vertices` | yes |
| `BGW.PlaneTree.tsum_weight_size_eq_tsum_excursions` | `BGW.Tree.WalkWeight` | yes |
| `BGW.PlaneTree.walkWeight_increments` | `BGW.Tree.WalkWeight` | yes |
| `BGW.PlaneTree.weight_leaf` | `BGW.Tree.Weight` | yes |
| `BGW.PlaneTree.weight_ne_zero_iff` | `BGW.Tree.Weight` | yes |
| `BGW.PlaneTree.weight_node` | `BGW.Tree.Weight` | yes |
| `BGW.PlaneTree.treeHeight_eq_vertices_sup` | `BGW.Tree.Width` | yes |
| `BGW.PlaneTree.treeWidth` | `BGW.Tree.Width` | yes |

950 declarations.
