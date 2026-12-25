# 0.Leanmathlibs — Locally Verified Lean 4 / Mathlib Proofs

## Verification & Compute Credits

* **Local Build, Verification & Compute:** **Nicholas Charles Mynhardt** (**Stratum Research Group**)
* **Note on Curated Snapshots:** Family directories (e.g., `openai-math/382_.../`, `openai-math/386_.../`) are **curated source snapshots**, not standalone Lake packages. All local builds run inside their full upstream Lake workspace before verified sources are copied here.
* **Index by Organization / Author:**
  * **Stratum Research Group (Original):** [`SRG/`](SRG/)
  * **Anthropic:** [`formal-math/`](formal-math/), [`fermats-last-theorem/`](fermats-last-theorem/)
  * **OpenAI:** [`openai-math/`](openai-math/), [`ten-proofs/`](ten-proofs/), [`NavierStokesAndEuler/`](NavierStokesAndEuler/)
  * **Google DeepMind:** [`formal-papers/`](formal-papers/), [`formal-papers-periods/`](formal-papers-periods/)
  * **AxiomMath:** [`Weil/`](Weil/)
  * **Lean FRO / TauCeti Project:** [`TauCeti/`](TauCeti/)
  * **Independent Researchers & Community:** [`ExoticFourSphere/`](ExoticFourSphere/) (L. Alpöge / Claude), [`navier-stokes/`](navier-stokes/) (L. Alpöge & T. Buckmaster), [`resolutionOfSingularities/`](resolutionOfSingularities/) (R. Brasca et al.), [`pfr/`](pfr/) (T. Tao et al.), [`riemann-hypothesis/`](riemann-hypothesis/), [`grh-lean/`](grh-lean/), [`schoenfeld-rh-lean/`](schoenfeld-rh-lean/)
* **Original Sources:**
  * [`SRG/`](SRG/) — Original Lean 4 + Mathlib discoveries & specifications by **Stratum Research Group**.
  * [`formal-math/`](formal-math/) — Machine-checked Lean 4 formalizations from `anthropics/formal-math` (Apache-2.0; original copyright & `NOTICE` preserved in each project).
  * [`ExoticFourSphere/`](ExoticFourSphere/) — Levent Alpöge / Claude disproof of the smooth 4D Poincaré conjecture (`leanprover/lean4:v4.33.1`, `15,127` jobs).
  * [`openai-math/`](openai-math/) — Machine-checked Lean 4 formalizations from `openai/math` (Apache-2.0; original copyright & `LICENSE` preserved).
  * [`resolutionOfSingularities/`](resolutionOfSingularities/) — Resolution of singularities and semistable reduction in positive, mixed, and zero characteristic (`riccardobrasca/resolutionOfSingularities`, `leanprover/lean4:v4.37.0-rc1`, `73,597` jobs + `FormalConjecturesResolution.lean`).
  * [`formal-papers/`](formal-papers/) — Machine-checked `PaperLib` reusable mathematical library from `google-deepmind/formal-papers` (Apache-2.0; `da9b15ab8c`, `leanprover/lean4:v4.37.0`, **43,611 / 43,611** modules verified, `152,311` jobs, exit `0` + full `@[megatheorem]` audit in [`formal-papers/MEGATHEOREMS.md`](formal-papers/MEGATHEOREMS.md)).
  * [`riemann-hypothesis/`](riemann-hypothesis/), [`grh-lean/`](grh-lean/), [`schoenfeld-rh-lean/`](schoenfeld-rh-lean/) — Machine-checked Lean 4 proofs of the Riemann Hypothesis, Generalized Riemann Hypothesis for Dirichlet $L$-functions, and Schoenfeld's explicit $\psi(x)$ prime-error bound equivalence (Apache-2.0; original `LICENSE`, `NOTICE`, and `ATTRIBUTION.md` preserved).
  * [`formal-papers-periods/`](formal-papers-periods/) — Locally verified standalone mathematical & computer science paper formalizations from `google-deepmind/formal-papers-<period>` (`pre1500`–`2018` currently pushed, Apache-2.0, `leanprover/lean4:v4.36.0`).
  * [`TauCeti/`](TauCeti/), [`pfr/`](pfr/), [`ten-proofs/`](ten-proofs/), [`NavierStokesAndEuler/`](NavierStokesAndEuler/), [`Weil/`](Weil/), [`navier-stokes/`](navier-stokes/), [`fermats-last-theorem/`](fermats-last-theorem/) — Additional locally verified Lean 4 landmark libraries & proofs (`TauCetiProject/TauCeti` Layer-2 library, Terence Tao's `teorth/pfr` Polynomial Freiman–Ruzsa Conjecture, OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* and *Finite time blowup for Navier–Stokes and Euler equations*, `AxiomMath/Weil` Weil Conjectures, Alpöge–Buckmaster's `tristanbuckmaster/navier-stokes`, and `anthropics/fermats-last-theorem`).

---

## Verified Items (Mathlib-Proofed on Local Compute)

### 0. [`SRG/`](SRG/) (42 Original Discovery & Specification Modules — Stratum Research Group)
Original Lean 4 (`v4.33.1`) + Mathlib formalizations by **Nicholas Charles Mynhardt** (**Stratum Research Group**), covering Lie-algebraic memory splitting, $E_8$/$\Lambda_{24}$/$\beta_8$ polytope lattice quantization, gyrovector & $\mathrm{Spin}(8)$ triality geometry, cognitive flow state machines, and epistemic soundness (`0` `sorry`, `0` custom axioms; see [`SRG/README.md`](SRG/README.md)).

### 1. `formal-math/` (5 / 5 Projects — Full `lake build` + `PrintAxioms.lean` Passed)
All headline theorems depend solely on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` `sorry` outside trusted `Challenge/` files:

| Project | Toolchain | `.lean` Files | Verified Scope |
|---|---|---|---|
| [`3sum-apsp/`](formal-math/3sum-apsp) | `leanprover/lean4:v4.33.1` | 434 | Word RAM algorithms for Exact Triangle, 3SUM, $(\min,+)$-product, APSP, Zero-Weight $k$-Clique (`2520` jobs + `PrintAxioms.lean`) |
| [`vp-vnp/`](formal-math/vp-vnp) | `leanprover/lean4:v4.33.1` | 324 | $\mathrm{VP} \neq \mathrm{VNP}$ & $\mathrm{VNP} \not\subseteq \overline{\mathrm{VP}}$ over every field (`9032` jobs + `PrintAxioms.lean`) |
| [`zeta23/`](formal-math/zeta23) | `leanprover/lean4:v4.33.0-rc2` | 326 | $> 2/3$ of Riemann zeta zeros simple & on critical line, Dirichlet $L$-functions (`9015` jobs + `PrintAxioms.lean`) |
| [`lattices/`](formal-math/lattices) | `leanprover/lean4:v4.34.1` | 4,328 | Quantum word RAM lattice algorithms & lattice cryptography (`9045` jobs + `PrintAxioms.lean`) |
| [`isp-hilbert-spaces/`](formal-math/isp-hilbert-spaces) | `leanprover/lean4:v4.34.1` | 16 | Bounded operator on $\ell^2(\mathbb{N},\mathbb{C})$ with no non-trivial closed invariant subspace (`8941` jobs + `PrintAxioms.lean`) |

---

### 2. `openai-math/` (429 Modules Built Across 239 Family Folders, `leanprover/lean4:v4.34.1`)

| Family Folder | Challenge | Solution Module |
|---|---|---|
| `007_Ordinary_two_point_correlations_and_the_corrected_` | `OrdinaryElliott` | `OAI.NumberTheory.OrdinaryCorrelations.Elliott.Main` |
| `008_The_Deligne_Drinfeld_conjecture` | `DeligneDrinfeld` | `OAI.Algebra.Drinfeld.Completion` |
| `009_Function_field_reconstruction_from_Milnor_K_theory` | `BogomolovPopInjectivity` | `OAI.Algebra.BogomolovPop.Injectivity` |
| `013_Ostmann_s_inverse_Goldbach_conjecture` | `OstmannComplete` | `OAI.NumberTheory.Ostmann.Complete` |
| `015_Torus_packet_equidistribution_in_prime_quartic_and` | `DukePrimeDegree` | `OAI.NumberTheory.DukePrimeDegree.MainUnconditional` |
| `017_The_irrationality_exponent_of_i_i_is_2` | `PiExponent` | `OAI.NumberTheory.PiExponent.Main` |
| `020_Squarefree_quartics_and_power_free_polynomial_valu` | `PowerFreeValues` | `OAI.NumberTheory.PowerFree.Main` |
| `024_An_asymptotic_formula_for_the_number_of_totients` | `TotientAsymptotic`, `TotientCompanionZero` | `OAI.NumberTheory.TotientAsymptotic.UnconditionalMain`, `OAI.NumberTheory.TotientAsymptotic.Main` |
| `025_Short_Egyptian_fractions` | `EgyptianFractions`, `ShortEgyptianFractions` | `OAI.NumberTheory.EgyptianFractions.Main`, `OAI.NumberTheory.ShortEgyptian.Main` |
| `026_Positive_lower_density_of_large_prime_gaps` | `PrimeGaps` | `OAI.NumberTheory.PrimeGaps.RatioCorollary` |
| `027_Potential_integral_density_on_curve_character_vari` | `CharacterVarietiesAllSeamsSupport` | `OAI.AlgebraicGeometry.CharacterVarieties.Seams.ProducedSolution` |
| `028_Uniformly_bounded_components_of_Gaussian_prime_gra` | `GaussianMoat` | `OAI.NumberTheory.GaussianMoat.Main` |
| `033_Iitaka_subadditivity_variation_and_logarithmic_add` | `LogKodairaFiberNegative` | `OAI.AlgebraicGeometry.LogKodaira.FiberNegative` |
| `039_Nagata_s_conjecture_and_maximal_Seshadri_constants` | `MaximalSeshadriConstants`, `Nagata` | `OAI.AlgebraicGeometry.Seshadri.Main`, `OAI.AlgebraicGeometry.PlaneCurves.Nagata` |
| `047_Zariski_cancellation_and_affine_fibrations_over_th` | `ComplexCancellation` | `OAI.Algebra.AffineCancellation.Main` |
| `049_A_stable_coordinate_counterexample_in_four_variabl` | `AbhyankarSathaye`, `CommutingDerivations`, `StableCoordinateFour` | `OAI.AlgebraicGeometry.AbhyankarSathaye.Counterexample`, `OAI.AlgebraicGeometry.CommutingDerivations.OrdinaryExtraMain`, `OAI.AlgebraicGeometry.StableCoordinate.Principal` |
| `050_A_counterexample_to_Griffiths_positivity_conjectur` | `QuadricBundles` | `OAI.Geometry.QuadricBundles.Main` |
| `052_Tangent_splittings_and_product_decompositions` | `KahlerSplitting`, `SplitTangentIntegrability` | `OAI.Geometry.KahlerSplitting.Main`, `OAI.Geometry.SplitTangent.RationalVariation` |
| `058_Semialgebraic_universal_covers_and_bounded_domains` | `SymmetricDomains` | `OAI.Analysis.SymmetricDomains.Main` |
| `066_Bounded_klt_complements_for_Fano_contractions` | `CartierChartCompactnessSupport` | `OAI.AlgebraicGeometry.CartierSections.ChartCompactness` |
| `072_Brennan_s_conjecture_and_the_integral_means_spectr` | `Brennan`, `BrennanSharp`, `StrictMeans` | `OAI.Analysis.IntegralMeans.Main`, `OAI.Analysis.IntegralMeans.SharpEndpoints`, `OAI.Analysis.StrictMeans.Main` |
| `073_The_Falconer_distance_conjecture` | `FalconerAllDimensions`, `PlanarFalconer` | `OAI.MeasureTheory.Falconer.Campaign123PlanarFurstenbergProof`, `OAI.MeasureTheory.Falconer.Main` |
| `075_The_L_log_L_Fourier_convergence_conjecture` | `FourierLLogL` | `OAI.Analysis.FourierLLogL.PaperMain` |
| `076_Real_ultraflat_Littlewood_polynomials_and_unbounde` | `AsymptoticallyMinimalLittlewood`, `LittlewoodFiniteFlatness` | `OAI.Analysis.Littlewood.Main`, `OAI.Analysis.Littlewood.FiniteFlatness` |
| `079_Local_smoothing_for_the_Euclidean_wave_equation` | `LocalSmoothing` | `OAI.Analysis.Fourier.LocalSmoothing.Comparator` |
| `082_Annular_variation_and_dyadic_absolute_bounds_for_t` | `TriangularHilbert` | `OAI.Analysis.TriangularHilbert.Main` |
| `083_Hilbert_transforms_along_Lipschitz_directions` | `LipschitzHilbert` | `OAI.Analysis.LipschitzHilbert.Main` |
| `084_The_geometric_case_of_the_Erd_s_similarity_conject` | `DyadicAvoidance` | `OAI.MeasureTheory.DyadicAvoidance.Main` |
| `085_Endpoint_Sobolev_regularity_of_centered_disk_avera` | `DiskMaximal`, `SignedFiniteBand` | `OAI.Analysis.DiskMaximal.Main`, `OAI.Analysis.SignedDisk.Main` |
| `087_The_Mahler_conjectures_functional_inequalities_and` | `GeneralMahler`, `MahlerConjecture`, `SymmetricMahlerEquality`, `SymmetricPolar` | `OAI.Geometry.Convex.GeneralMahler.Theorem`, `OAI.Analysis.Mahler.MainTheorem`, `OAI.Analysis.Mahler.Classification`, `OAI.Geometry.PolarProducts.Main` |
| `088_Sharp_projection_body_inequalities_and_a_counterex` | `PettyProjectionVolume`, `ProjectionCounterexample`, `ProjectionVolume` | `OAI.Geometry.ProjectionBodies.Main`, `OAI.Geometry.ProjectionBody.Counterexample`, `OAI.Geometry.ProjectionVolume.ProductCounterexample` |
| `089_Bounded_distortion_i_L_i_sub_1_sub_embeddings_of_p` | `BoundedTreewidthL1`, `PlanarL1` | `OAI.Combinatorics.TreewidthL1.Main`, `OAI.Combinatorics.PlanarL1.Embedding` |
| `090_Triangular_lattice_optimality_long_range_Riesz_and` | `AtomicGaussian`, `TriangularEnergy`, `TriangularGaussian` | `OAI.Analysis.Triangular.Main`, `OAI.Analysis.Triangular.Energy.Universal`, `OAI.Analysis.Triangular.GaussianMinorants` |
| `091_Logarithmic_and_i_L_i_sub_i_p_i_sub_Brunn_Minkowsk` | `LogBrunnMinkowski` | `OAI.Geometry.LogVolume.BrunnMinkowski` |
| `092_The_optimal_order_of_convex_body_covering_density` | `CoveringDensity`, `SingleLatticeCovering` | `OAI.Geometry.CoveringDensity.Main`, `OAI.Geometry.LatticeCovering.Main` |
| `094_Subpolynomial_dimension_reduction_in_i_L_i_sub_i_p` | `SubpolynomialLp` | `OAI.Analysis.LpDimension.Main` |
| `095_Hyperbolicity_cones_without_semidefinite_lifts` | `HyperbolicCones` | `OAI.Analysis.HyperbolicCones.Main` |
| `096_The_Gaussian_propeller_conjecture_in_every_dimensi` | `GaussianPropeller` | `OAI.Probability.GaussianPropeller.Main` |
| `097_The_Euclidean_Steinitz_Bergstr_m_bound` | `SteinitzBergstrom` | `OAI.Analysis.Steinitz.Main` |
| `098_Compact_counterexamples_to_bi_Lipschitz_dimension_` | `CompactBanach`, `DoublingHilbert` | `OAI.Geometry.DoublingHilbert.CompactBanach`, `OAI.Geometry.DoublingHilbert.Main` |
| `099_The_sharp_exponential_scale_of_edit_distance_disto` | `BinaryEditLower`, `EditDistance`, `FiniteCircle`, `TreeEdit` | `OAI.Combinatorics.BinaryEdit.BinaryLowerBound`, `OAI.Combinatorics.EditDistance.Main`, `OAI.Combinatorics.FiniteCircle.Main`, `OAI.Combinatorics.TreeEdit.TorusLowerBound` |
| `100_Cylinder_coverings_below_the_half_area_bound` | `CylinderCovering`, `RuledCovering`, `TriangularCovering` | `OAI.Geometry.CylinderCovering.Main`, `OAI.Geometry.RuledCovering.Main`, `OAI.Geometry.TriangularCovering.Main` |
| `102_The_Unique_Games_Conjecture_and_optimal_approximat` | `DirectedFeedback`, `MinUncut`, `OptimalMaxCut`, `UniqueGamesTheorem`, `VertexCover` | `OAI.Computability.DirectedFeedback.Main`, `OAI.Computability.MinUncut.Main`, `OAI.Computability.MaxCut.Main`, `OAI.Computability.UniqueGames.Main`, `OAI.Computability.VertexCover.Main` |
| `103_Exact_derandomization_of_logarithmic_space_mathsf_` | `LogspaceEquality` | `OAI.Computability.Logspace.Equality` |
| `104_Quasipolynomial_algorithms_for_mean_payoff_stochas` | `RandomizedMeanPayoff`, `TruffetCounterexample` | `OAI.Computability.RandomMean.Main`, `OAI.Optimization.Tropical.TruffetCounterexample` |
| `105_Perfect_completeness_for_2_to_1_games` | `PerfectCompleteness` | `OAI.Computability.PerfectCompleteness.Main` |
| `106_Hardness_of_coloring_three_colorable_graphs` | `IndependentSets` | `OAI.Combinatorics.IndependentSets.Main` |
| `108_A_cubic_permanent_determinant_lower_bound` | `PermanentCubic`, `SmoothInitialForm` | `OAI.Algebra.Determinantal.Main`, `OAI.Algebra.Determinantal.InitialForm` |
| `110_Optimal_order_randomized_i_k_i_server_on_arbitrary` | `KServer`, `UniformKServer` | `OAI.Combinatorics.KServer.Main`, `OAI.Combinatorics.UniformKServer.Main` |
| `111_One_sample_matroid_prophet_inequalities_against_an` | `MatroidProphet`, `MatroidSecretary` | `OAI.Probability.MatroidProphet.Main`, `OAI.Probability.MatroidSecretary.Main` |
| `112_Beyond_the_square_root_exponent_for_depth_three_ci` | `DepthThree` | `OAI.Computability.DepthThree.Main` |
| `113_Approximate_counting_and_entropy_of_perfect_matchi` | `BinaryMatching`, `MatchingEntropy`, `MatchingEntropyBounds`, `MatchingFPRAS`, `SingletonLoopMatching`, `TriangleFace` | `OAI.Computability.MatchingCount.BinarySolve`, `OAI.Combinatorics.PerfectMatching.Main`, `OAI.Combinatorics.MatchingEntropy.Main`, `OAI.Combinatorics.MatchingCount.Main`, `OAI.Computability.LoopMatching.Endpoint`, `OAI.Combinatorics.TriangleFace.Main` |
| `114_Approximate_counting_of_common_integer_polymatroid` | `CommonBasesFPRAS` | `OAI.Combinatorics.MatroidCounting.CommonBases` |
| `115_Sampling_and_counting_contingency_tables_with_arbi` | `ContingencyTables` | `OAI.Combinatorics.ContingencyTables.UnconditionalMain` |
| `116_Uniform_black_box_noncommutative_identity_testing_` | `FormulaHitting`, `RationalHitting` | `OAI.Algebra.FormulaHitting.Hitting`, `OAI.Computability.RationalHitting.Main` |
| `117_Uniform_sparsest_cut_hardness_and_semidefinite_gap` | `UniformSparsestCut` | `OAI.Combinatorics.SparsestCut.Main` |
| `118_Bin_packing_and_unbounded_configuration_LP_gaps` | `BinPackingGap` | `OAI.Computability.BinPacking.Main` |
| `119_The_Courtade_Kumar_and_Hellinger_conjectures` | `CourtadeKumar`, `SoftChannel204` | `OAI.InformationTheory.BooleanNoise.Main`, `OAI.InformationTheory.SoftChannel.Main` |
| `121_Almost_linear_approximation_of_edit_distance` | `EditApproximation` | `OAI.Combinatorics.EditApproximation.Specification.RawBandMain` |
| `122_Quantitative_trace_reconstruction_bounds_with_a_un` | `TraceReconstruction` | `OAI.Probability.TraceReconstruction` |
| `124_Polynomial_time_scheduling_on_three_identical_mach` | `ThreeMachine` | `OAI.Computability.Scheduling.Main` |
| `125_The_metric_i_k_i_median_approximation_threshold_an` | `KMedianRecovery`, `KMedianRefinedRecovery`, `KMedianThreshold`, `MetricKMedian` | `OAI.Combinatorics.KMedianRecovery.Main`, `OAI.Combinatorics.KMedianRecovery.Refined.Recovery`, `OAI.Combinatorics.KMedian.Threshold`, `OAI.Combinatorics.KMedian.Main` |
| `126_Exponential_semidefinite_complexity_of_perfect_mat` | `MatchingAffineLift`, `MatchingPSD` | `OAI.Combinatorics.MatchingPSD.AffineLift`, `OAI.Combinatorics.MatchingPSD.Main` |
| `127_Average_sensitivity_of_polynomial_threshold_functi` | `GotsmanLinial` | `OAI.Combinatorics.GotsmanLinial.Main` |
| `128_A_factor_two_approximation_for_shortest_common_sup` | `Superstring` | `OAI.Computability.Superstring.Main` |
| `129_Exponential_state_costs_for_two_way_automata` | `OneWayLiveness`, `TwoWayComplementation`, `TwoWayDeterminization` | `OAI.Combinatorics.Automata.Main`, `OAI.Combinatorics.TwoWayAutomata.Main`, `OAI.Combinatorics.TwoWayAutomata.ExplicitFamily` |
| `131_Rapid_mixing_of_graph_switches_for_every_degree_se` | `SwitchChain` | `OAI.Probability.SwitchChain.Main` |
| `132_A_superquadratic_separation_of_sensitivity_and_blo` | `SensitivitySeparation` | `OAI.Combinatorics.Sensitivity.Separation` |
| `133_The_computational_complexity_of_Weisfeiler_Leman_r` | `ParityLifts`, `VariableWL`, `WLIdentification`, `WeisfeilerLeman` | `OAI.Combinatorics.ParityLifts.Main`, `OAI.Combinatorics.VariableWL.Completeness`, `OAI.Computability.WLIdentification.Main`, `OAI.Computability.WeisfeilerLeman.Main` |
| `134_Generalized_star_height_at_most_three` | `GeneralizedStarHeight` | `OAI.Computability.StarHeight.Main` |
| `135_Homogeneous_depth_five_lower_bounds_for_iterated_m` | `DepthFive` | `OAI.Algebra.DepthFive.Bounds` |
| `137_One_tape_time_simulation_in_two_fifths_power_space` | `OneTapeSpace` | `OAI.Computability.SpaceSimulation.Main` |
| `139_Subpolynomial_query_complexity_for_log_concave_sam` | `LogConcaveQuery` | `OAI.Probability.LogConcave.Main` |
| `140_Memory_sample_lower_bounds_for_noiseless_Gaussian_` | `GaussianFiniteEntropy`, `GaussianInformation`, `GaussianReplacement`, `MemoryPrecision`, `NoiselessRegression`, `PosteriorReplicas`, `ProjectionMoments`, `SubsphereCurrent` | `OAI.Probability.Localization.Main`, `OAI.Probability.GaussianInformation.Main`, `OAI.Probability.GaussianReplacement.FiberEquality`, `OAI.Probability.MemoryPrecision.Main`, `OAI.Probability.GaussianRegression.Main`, `OAI.Probability.PosteriorReplicas.Main`, `OAI.Probability.ProjectionMoments.Main`, `OAI.Probability.Subsphere.Main` |
| `143_Hilbert_s_sixteenth_problem_uniform_bounds_for_lim` | `QuinticLienard` | `OAI.Analysis.LienardCycles.Main` |
| `144_Banach_s_simple_Lebesgue_spectrum_problem` | `ThreeTorus` | `OAI.Dynamics.ThreeTorus.Main` |
| `145_Rokhlin_s_multiple_mixing_problem` | `Rokhlin` | `OAI.Dynamics.MultipleMixing.Main` |
| `146_Positive_metric_entropy_for_the_standard_map` | `StandardMapComponents`, `StandardMapEntropy`, `StandardMapLyapunov` | `OAI.Dynamics.StandardMap.ComponentsMain`, `OAI.Dynamics.StandardMap.EntropyEndpoint`, `OAI.Dynamics.StandardMap.EntropyLyapunov` |
| `148_The_entropy_rate_dimension_formula_for_self_simila` | `SelfSimilar`, `SelfSimilarCorollaries` | `OAI.MeasureTheory.SelfSimilar.Main`, `OAI.MeasureTheory.SelfSimilar.DimensionCorollaries` |
| `149_Classwise_permanence_for_weakly_reversible_mass_ac` | `MassAction` | `OAI.Analysis.MassAction.Main` |
| `150_Weak_mixing_of_triangular_billiards_with_an_irrati` | `IrrationalTriangleBilliard` | `OAI.Dynamics.TriangleBilliards.Main` |
| `151_A_i_C_i_sup_1_sup_counterexample_to_the_entropy_co` | `C1EntropyCounterexample` | `OAI.Dynamics.EntropyCounterexample.Counterexample` |
| `152_Zero_entropy_does_not_guarantee_a_smooth_positive_` | `SmoothObstruction` | `OAI.Dynamics.SmoothObstruction.Main` |
| `155_A_counterexample_to_periodic_tiling_in_dimension_t` | `PeriodicTilingThree` | `OAI.Geometry.PeriodicTiling.Main` |
| `156_Borsuk_s_conjecture_fails_in_dimension_nine` | `BorsukNine` | `OAI.Geometry.Borsuk.Main` |
| `157_Graph_coloring_clique_minors_and_Colin_de_Verdi_re` | `HadwigerCounterexample`, `ListHadwiger` | `OAI.Combinatorics.HadwigerCounterexample.Main`, `OAI.Combinatorics.ListHadwiger.Main` |
| `158_The_Euclidean_plane_cannot_be_colored_with_five_co` | `EuclideanFiveColor`, `PlaneColoring` | `OAI.Geometry.PlaneColoring.Five`, `OAI.Geometry.PlaneColoring.Main` |
| `159_Erd_s_s_reciprocal_sum_conjecture_and_quasipolynom` | `ErdosReciprocal` | `OAI.Combinatorics.Progressions.Main` |
| `160_Superexponential_van_der_Waerden_numbers` | `QuantitativeVanDerWaerden` | `OAI.Combinatorics.ProgressionColoring.Main` |
| `161_Counterexamples_to_Sidorenko_s_conjecture_and_the_` | `SidorenkoCounterexample` | `OAI.Combinatorics.Sidorenko.RandomHost` |
| `162_Counterexamples_to_Ryser_s_covering_conjecture` | `BalancedRyser`, `RyserCovering`, `RyserOddExtensions` | `OAI.Combinatorics.BalancedRyser.Main`, `OAI.Combinatorics.Ryser.Construction.Main`, `OAI.Combinatorics.Ryser.OddExtensions` |
| `165_The_Harary_Hill_and_Zarankiewicz_crossing_number_f` | `BipartiteCrossing`, `CompleteCrossing` | `OAI.Combinatorics.Crossing.Main`, `OAI.Combinatorics.CompleteCrossing.Main` |
| `167_Planar_distinct_distances_and_unit_distance_bounds` | `PinnedDistances`, `PlanarUnitDistances` | `OAI.Geometry.PinnedDistances.Main`, `OAI.Geometry.UnitDistances.Main` |
| `168_Combinatorial_invariance_of_Kazhdan_Lusztig_polyno` | `KLInvariance` | `OAI.RepresentationTheory.KazhdanLusztig.Invariance` |
| `169_Shareshian_Wachs_elementary_positivity` | `ElementaryPositivity` | `OAI.Combinatorics.Chromatic.Main` |
| `170_Sharp_logarithmic_exponents_for_off_diagonal_Ramse` | `RamseyFive`, `SharpLogRamsey` | `OAI.Combinatorics.RamseyFive.Main`, `OAI.Combinatorics.SharpRamsey.Main` |
| `172_Classification_of_finite_Euclidean_Ramsey_configur` | `EuclideanRamsey`, `EuclideanRamseyCircle`, `EuclideanRamseyNine`, `EuclideanRamseyQuadratic`, `EuclideanRamseySpherical`, `EuclideanRamseyTransitive`, `GrahamSpherical` | `OAI.Combinatorics.EuclideanRamsey.Main`, `OAI.Combinatorics.EuclideanRamsey.Circle`, `OAI.Combinatorics.EuclideanRamsey.NineStatement`, `OAI.Combinatorics.EuclideanRamsey.Quadratic`, `OAI.Combinatorics.EuclideanRamsey.Spherical`, `OAI.Combinatorics.EuclideanRamsey.Transitive`, `OAI.Combinatorics.SphericalRamsey.Main` |
| `173_Seymour_s_second_neighborhood_conjecture` | `SeymourSecondNeighborhood` | `OAI.Combinatorics.SecondNeighborhood.Main` |
| `174_Deterministic_construction_of_strong_thin_spanning` | `AlgorithmicThinTrees`, `StrongThinTree` | `OAI.Combinatorics.ThinTrees.AlgorithmicMain`, `OAI.Combinatorics.ThinTrees.Main` |
| `175_Talagrand_s_expectation_thresholds_discrete_convex` | `TalagrandDiscreteConvexity`, `TalagrandExpectationThreshold` | `OAI.Combinatorics.DiscreteConvexity.Main`, `OAI.Combinatorics.ExpectationThreshold.Main` |
| `176_The_second_Kahn_Kalai_conjecture_with_an_edge_coun` | `SecondKahnKalai` | `OAI.Combinatorics.GraphThreshold.Main` |
| `177_Bounded_degree_coboundary_expanders` | `CoboundaryExpanders` | `OAI.Combinatorics.Coboundary.Main` |
| `179_The_circulant_Hadamard_and_Barker_sequence_conject` | `CirculantHadamard`, `EvenBarker` | `OAI.LinearAlgebra.CirculantHadamard.Main`, `OAI.LinearAlgebra.Barker.Main` |
| `180_Barnette_s_Hamiltonian_cycle_conjecture` | `BarnetteHamiltonian` | `OAI.Combinatorics.Hamiltonian.Main` |
| `181_The_Erd_s_Gallai_cycle_decomposition_conjecture` | `CycleDecomposition` | `OAI.Combinatorics.CycleDecomposition.Main` |
| `182_Power_savings_for_intersective_polynomial_differen` | `SquareDifference` | `OAI.Combinatorics.SquareDifference.Main` |
| `183_Power_savings_for_planar_halving_lines_and_i_k_i_s` | `HalvingLines` | `OAI.Combinatorics.HalvingLines.Main` |
| `184_Correspondence_coloring_with_a_fixed_forbidden_sub` | `CliqueFreeLog` | `OAI.Combinatorics.CliqueFree.Main` |
| `185_Counterexamples_to_infinite_matroid_intersection_a` | `InfiniteMatroid`, `InfiniteMatroidCorollaries` | `OAI.Combinatorics.InfiniteMatroid.Main`, `OAI.Combinatorics.InfiniteMatroid.Corollaries` |
| `186_Uniform_influence_and_sharp_thresholds_for_graph_a` | `SharpThreshold` | `OAI.Combinatorics.SharpThreshold.Main` |
| `187_Snaky_in_21_Maker_moves` | `SnakyCertificate`, `SnakyConditional`, `SnakyTwentyOne` | `OAI.Combinatorics.SnakyCertificate.Main`, `OAI.GameTheory.SnakyConditional.Main`, `OAI.GameTheory.SnakyTwentyOne.Main` |
| `188_The_sharp_terminal_leave_in_random_triangle_remova` | `TriangleRemoval` | `OAI.Combinatorics.TriangleRemoval.Main` |
| `189_Cycle_clique_Ramsey_numbers` | `CycleCliqueRamsey` | `OAI.Combinatorics.Ramsey.CycleClique.Main` |
| `190_Polynomial_removal_fails_for_ordered_binary_matric` | `MatrixRemoval` | `OAI.Combinatorics.MatrixRemoval.Main` |
| `191_A_power_improvement_in_the_Heilbronn_triangle_lowe` | `HeilbronnTriangle` | `OAI.Geometry.HeilbronnTriangle.Main` |
| `192_Boolean_functions_violate_the_square_root_degree_b` | `SquareRootDegree` | `OAI.Combinatorics.BooleanFunctions.Main` |
| `194_Lech_s_multiplicity_conjecture` | `DuttaDomain` | `OAI.RingTheory.Multiplicity.Main` |
| `195_A_counterexample_to_the_small_Cohen_Macaulay_modul` | `SurfaceConeCandidateSupport` | `OAI.AlgebraicGeometry.SurfaceCones.CandidateRing` |
| `196_A_counterexample_to_Kaplansky_s_zero_divisor_conje` | `TorsionFreeZeroDivisors` | `OAI.Algebra.GroupRing.Main` |
| `197_A_torsion_free_group_algebra_that_is_not_directly_` | `GroupRingDeterminant`, `KaplanskyDirectFiniteness`, `KaplanskyFinitelyPresented`, `OddKaplansky` | `OAI.Analysis.GroupDeterminants.Main`, `OAI.RingTheory.DirectFiniteness.Main`, `OAI.RingTheory.DirectFiniteness.FinitelyPresented`, `OAI.Algebra.OddKaplansky.Main` |
| `198_A_counterexample_to_finitistic_dimension_finitenes` | `FinitisticAsymmetry`, `LittleFinitistic` | `OAI.Algebra.FinitisticAsymmetry.Main`, `OAI.Algebra.Finitistic.Main` |
| `199_Counterexamples_to_Auslander_Reiten_Tachikawa_and_` | `AuslanderReiten`, `Tachikawa` | `OAI.Algebra.AuslanderReiten.All`, `OAI.RingTheory.Tachikawa.Counterexample` |
| `205_Saxl_s_conjecture_and_universal_tensor_squares` | `Saxl` | `OAI.RepresentationTheory.Saxl.Main` |
| `206_Finite_lattice_representation_and_undecidability` | `FiniteCongruenceGraph` | `OAI.Algebra.Universal.GraphCriterion` |
| `207_The_Bass_conjecture_for_all_discrete_groups` | `BassTorsionFree`, `BassTrace` | `OAI.RingTheory.BassTrace.TorsionFree`, `OAI.RingTheory.BassTrace.Main` |
| `210_Foulkes_conjecture_for_sixth_powers_and_quadratic_` | `FoulkesHowe` | `OAI.RepresentationTheory.FoulkesHowe.Stabilization` |
| `211_The_geometric_phase_diagram_diffusion_and_spectra_` | `FKCRT` | `OAI.Probability.FKMaps.Convergence` |
| `212_Planar_first_passage_geometry_and_the_absence_of_b` | `GammaPassage`, `PlanarFirstPassage` | `OAI.Probability.GammaPassage.Differentiability`, `OAI.Probability.FirstPassage.BoundaryCurve` |
| `213_Critical_percolation_on_every_quasi_transitive_gra` | `CriticalPercolation`, `CriticalZ3` | `OAI.Probability.CriticalPercolation.Main`, `OAI.Probability.CriticalZ3.Main` |
| `214_The_Benjamini_Schramm_nonuniqueness_conjecture` | `BenjaminiSchramm`, `CayleyPercolation` | `OAI.Probability.BenjaminiSchramm.Main`, `OAI.Probability.UnimodularPercolation.CayleyMain` |
| `215_Canonical_O_3_continuum_limit_and_exact_O_4_mass_a` | `ClassicalON` | `OAI.Probability.ClassicalON.Main` |
| `218_Conformal_universality_for_weakly_interacting_and_` | `BufferedIsing` | `OAI.Probability.Ising.Main` |
| `220_Directional_zero_one_laws_beyond_iid_environments_` | `DirectionalBallisticity`, `DirectionalWalk`, `VelocityHemisphere` | `OAI.Probability.Ballisticity.Main`, `OAI.Probability.DirectionalWalk.Main`, `OAI.Probability.Ballisticity.VelocityHemisphere` |
| `221_The_M_zard_Parisi_formula_for_diluted_spin_glasses` | `DilutedSpin` | `OAI.Probability.DilutedSpin.Main` |
| `222_Perceptron_free_energies_and_microscopic_jamming_e` | `IsingFiniteness`, `PerceptronFreeEnergy`, `SphericalField` | `OAI.Probability.IsingPerceptron.VariationalFiniteness`, `OAI.Probability.Perceptron.Main`, `OAI.Probability.SphericalField.Main` |
| `227_Critical_SK_autocorrelation_processes_and_dynamics` | `CriticalSK`, `CriticalSKMixing`, `SKBarriers`, `SKHighTemperature`, `SKRatio` | `OAI.MathematicalPhysics.CriticalSK.Main`, `OAI.MathematicalPhysics.CriticalMixing.Main`, `OAI.Probability.SKBarriers.Main`, `OAI.Probability.SKGap.Main`, `OAI.Probability.SKRatio.Main` |
| `228_Continuum_phase_transitions_for_radial_pair_potent` | `ContinuumTransition`, `RadialDensityInterval`, `RadialTransition` | `OAI.Probability.ContinuumTransition.Main`, `OAI.Probability.RadialTransition.DensityInterval`, `OAI.Probability.RadialTransition.Main` |
| `229_Exact_three_and_four_state_reconstruction_threshol` | `ThreeStateSupercritical`, `ThreeStateTreeClauses` | `OAI.Probability.ThreeState.Main`, `OAI.Probability.ThreeStateClauses.Main` |
| `230_Exact_Hausdorff_gauges_for_SLE` | `SLELowerPositivity` | `OAI.Probability.SLE.LowerPositivity` |
| `231_The_free_uniform_spanning_forest_is_a_factor_of_II` | `FreeUniformSpanningForest`, `StronglyRayleighDPP` | `OAI.Probability.SpanningForest.Factor`, `OAI.Probability.StrongRayleigh.Main` |
| `234_All_temperature_pressure_of_orthogonally_invariant` | `InvariantIsing` | `OAI.Probability.InvariantIsing.Unconditional` |
| `235_Limiting_random_SAT_thresholds_sharp_variance_and_` | `FixedClauseThreshold`, `SATComputability`, `SATSharpness`, `SATVariance` | `OAI.Probability.RandomSAT.Main`, `OAI.Probability.SATComputability.Main`, `OAI.Probability.SATVariance.Sharpness`, `OAI.Probability.SATVariance.Main` |
| `236_The_exact_factor_of_IID_threshold_for_free_Ising_s` | `FreeIsing` | `OAI.Probability.FreeIsing.Main` |
| `237_The_three_quarter_exponent_for_honeycomb_self_avoi` | `CriticalStripMass`, `HoneycombBridgeFiniteness`, `HoneycombBridgeMassSupport`, `HoneycombFreeEnergy` | `OAI.Combinatorics.StripMass.Main`, `OAI.Combinatorics.HoneycombCorridor.BridgeFiniteness`, `OAI.Combinatorics.HoneycombChords.BridgeMass`, `OAI.Probability.Honeycomb.FreeEnergy` |
| `238_Optimal_logarithmic_mixing_of_the_Thorp_shuffle` | `BinarySweep`, `CoordinateSweeps`, `CoordinateTrace`, `FourRowPermanent`, `OccupiedOverlap`, `PartialPermutation`, `SignedSweepMoment`, `SpinAngle`, `ThorpFirstReciprocal`, `ThorpRemaining`, `ThorpRouting`, `ThorpWeightedCompatibility`, `WeightedSweepMoments` | `OAI.Probability.BinarySweep.Main`, `OAI.Probability.CoordinateSweeps.Main`, `OAI.Probability.ThorpRouting.RegularTrace`, `OAI.Combinatorics.Permanent.Main`, `OAI.RepresentationTheory.RowColumn.Occupied`, `OAI.RepresentationTheory.PartialPermutation.Main`, `OAI.Probability.SignedSweeps.Main`, `OAI.RepresentationTheory.SpinAngle.TypeAngle`, `OAI.Probability.ThorpShuffle.FirstMain`, `OAI.Probability.ThorpResults.FullDevelopment`, `OAI.Probability.ThorpRouting.Main`, `OAI.Probability.ThorpCompatibility.Main`, `OAI.Probability.CubeShuffle.WeightedMoments` |
| `240_Shelah_s_eventual_categoricity_and_the_prescribed_` | `CHObstruction` | `OAI.ModelTheory.Categoricity.Main` |
| `241_Rigidity_of_the_Turing_degrees` | `DegreeRigidity` | `OAI.Computability.DegreeRigidity.Main` |
| `242_Single_fold_Diophantine_representations_and_undeci` | `SingleFold` | `OAI.NumberTheory.SingleFold.Main` |
| `243_Separating_choiceless_counting_from_polynomial_tim` | `ChoicelessPolynomialTime`, `WitnessedChoice` | `OAI.ModelTheory.Choiceless.Separation`, `OAI.Computability.WitnessedChoice.Main` |
| `244_The_Partition_Principle_does_not_imply_Choice` | `PartitionConsistency`, `PartitionPrinciple` | `OAI.SetTheory.PartitionConsistency.Main`, `OAI.SetTheory.PartitionPrinciple.Main` |
| `245_Weak_normalization_implies_strong_normalization_in` | `TypeSystemNormalization` | `OAI.Computability.TypeSystem.Normalization` |
| `246_Cannon_s_conjecture` | `CannonGeometricAction` | `OAI.Geometry.Cannon.Main` |
| `247_An_infinite_finitely_presented_residually_finite_2` | `PeriodicGroup` | `OAI.GroupTheory.PeriodicGroups.Main` |
| `248_Thompson_s_group_i_F_i_is_nonamenable` | `ThompsonNonamenability` | `OAI.GroupTheory.Thompson.Main` |
| `249_A_finitely_generated_Eilenberg_Ganea_counterexampl` | `EilenbergGanea` | `OAI.Topology.EilenbergGanea.Main` |
| `250_Boone_Higman_embeddings_with_higher_finiteness` | `BooneHigman`, `SimpleOvergroups`, `UniversalFInfinity` | `OAI.GroupTheory.BooneHigman.Main`, `OAI.GroupTheory.SimpleOvergroups.Main`, `OAI.GroupTheory.UniversalGroup.Main` |
| `251_Amenability_unitarizability_and_strong_Ulam_stabil` | `Dixmier`, `DixmierAllDiscrete` | `OAI.Analysis.Unitarizability.UniverseTransport`, `OAI.Analysis.Unitarizability.AllDiscrete` |
| `252_A_torsion_free_hyperbolic_group_that_is_neither_re` | `TorsionFreeHyperbolic` | `OAI.GroupTheory.Hyperbolic.Main` |
| `253_An_infinite_finitely_presented_simple_amenable_gro` | `SimpleAmenable` | `OAI.GroupTheory.SimpleAmenable.Main` |
| `254_Classifying_spaces_and_geometric_obstructions_for_` | `ArtinCAT0`, `ArtinParabolicIntersections`, `HarmonicArtin` | `OAI.GroupTheory.ArtinCAT0.Main`, `OAI.Topology.ArtinGroups.ParabolicIntersections.Main`, `OAI.Topology.ArtinGroups.Main` |
| `256_Nonsingular_systems_of_equations_over_arbitrary_gr` | `Kervaire` | `OAI.GroupTheory.Kervaire.Main` |
| `257_A_hyperbolic_group_without_a_geometric_CAT_0_actio` | `HyperbolicObstruction` | `OAI.Geometry.HyperbolicGroups.Main` |
| `260_Spacetime_Penrose_inequalities_enclosing_area_char` | `CKSBondiPenrose` | `OAI.Geometry.Relativity.CKS.ComparatorMain` |
| `261_Localization_and_delocalization_in_the_Anderson_mo` | `PlanarAndersonSpectrum` | `OAI.MathematicalPhysics.PlanarAnderson.Spectrum` |
| `262_Sharp_finite_matrix_Lieb_Thirring_inequalities_and` | `LiebThirring` | `OAI.Analysis.LiebThirring.Main` |
| `263_The_ionization_and_generalized_ionization_conjectu` | `CoulombIonization`, `CoulombRadii` | `OAI.Analysis.CoulombIonization.Main`, `OAI.Analysis.CoulombRadii.Main` |
| `266_Exactly_three_mutually_unbiased_bases_in_dimension` | `HadamardCubeFiber`, `MUBSix` | `OAI.LinearAlgebra.Hadamard.Main`, `OAI.Analysis.MutuallyUnbiased.Main` |
| `267_Positive_temperature_Bose_Einstein_condensation_an` | `HardSphere` | `OAI.Analysis.HardSphere.Main` |
| `269_Uniform_Laughlin_gap_and_stability_under_bounded_s` | `Laughlin`, `LaughlinFock`, `LaughlinGap`, `LaughlinPlanar` | `OAI.Analysis.Laughlin.Main`, `OAI.Analysis.LaughlinFock.Main`, `OAI.Analysis.LaughlinGap.Main`, `OAI.Analysis.Laughlin.UniformGap` |
| `271_Bloch_s_law_its_lattice_correction_and_the_spheric` | `Heisenberg` | `OAI.MathematicalPhysics.Heisenberg.Main` |
| `272_Entanglement_without_distillable_secret_key` | `DimensionTenChannel`, `DimensionTenPair` | `OAI.Analysis.Quantum.DimensionTen.Channel`, `OAI.Analysis.Quantum.DimensionTen.Main` |
| `273_The_entropy_photon_number_inequality` | `EntropyPhotonNumber` | `OAI.InformationTheory.PhotonNumber.Inequality` |
| `274_Parity_is_not_in_QAC_sup_0_sup` | `QACParity`, `RegularParity` | `OAI.InformationTheory.QuantumCircuit.Parity`, `OAI.InformationTheory.QuantumCircuit.Main` |
| `276_Classical_capacity_of_generalized_amplitude_dampin` | `AmplitudeDamping` | `OAI.InformationTheory.AmplitudeDamping.Main` |
| `277_Threshold_repetition_for_entangled_games` | `EntangledGames` | `OAI.Probability.EntangledGames.Main` |
| `279_Exact_quantum_factoring_over_a_fixed_finite_gate_s` | `ExactQuantumFactoring` | `OAI.Computability.QuantumFactoring.Main` |
| `280_Unitary_vertex_operator_algebras_and_conformal_net` | `VertexAlgebraNet` | `OAI.RepresentationTheory.VertexAlgebra.MinimalComparator` |
| `281_QAOA_attains_the_SK_optimum_in_the_thermodynamic_f` | `SKFullSupport`, `SKValue` | `OAI.Probability.SKSupport.Main`, `OAI.Probability.SKValue.Main` |
| `287_Isomorphism_of_the_free_group_factors` | `InterpolatedFactors` | `OAI.Analysis.InterpolatedFactors.Interpolation` |
| `288_Kadison_s_similarity_conjecture` | `KadisonSimilarity`, `UniformCommutator` | `OAI.Analysis.KadisonSimilarity.UnconditionalSimilarity`, `OAI.Analysis.Commutator.Main` |
| `290_Relative_bicentralizers_and_modular_spectral_recov` | `BoundedRecovery` | `OAI.Analysis.ModularRecovery.Main` |
| `291_Cuntz_comparison_nuclear_dimension_and_equivariant` | `UniformGamma` | `OAI.Analysis.TracialSplitting.Challenge` |
| `292_Kirchberg_s_mathcal_O_2_norm_ultrapower_embedding_` | `NuclearUltrapower` | `OAI.Analysis.NuclearUltrapower.Main` |
| `293_Invariant_projections_hyperinvariant_subspaces_and` | `BackwardIntertwiners`, `ContinuousCircleWeight`, `FiniteFactor`, `HyperinvariantSubspaces`, `IrrationalRotation`, `ProductBrown` | `OAI.Analysis.BackwardIntertwiners.AlgebraCorollary`, `OAI.Analysis.RotationWeights.Main`, `OAI.Analysis.FiniteFactor.Main`, `OAI.Analysis.Hyperinvariant.Main`, `OAI.Analysis.IrrationalRotation.Main`, `OAI.Analysis.BrownMeasure.Main` |
| `294_Kaplansky_s_quasitrace_conjecture_and_failure_of_t` | `KaplanskyQuasitrace`, `KaplanskyStableFiniteness` | `OAI.Analysis.Kaplansky.Main`, `OAI.Analysis.Kaplansky.StableFiniteness` |
| `295_The_Kadison_Ringrose_cohomology_conjecture` | `KadisonRingrose` | `OAI.Analysis.BoundedHochschild.MainResult` |
| `296_The_generator_problem_for_finite_factors` | `FactorGeneration`, `RelativeGeneration` | `OAI.Analysis.FactorGeneration.Main`, `OAI.Analysis.RelativeGeneration.Main` |
| `297_A_ZFC_counterexample_to_Naimark_s_problem` | `Naimark` | `OAI.Analysis.Naimark.Tracial` |
| `298_Two_notions_of_free_entropy_differ_even_when_both_` | `FiniteEntropySeparation` | `OAI.Analysis.FreeEntropy.Main` |
| `299_The_Kirchberg_R_rdam_character_criterion_and_infin` | `CharacterCriterion` | `OAI.Analysis.CharacterCriterion.Main` |
| `301_Trace_cones_and_Razak_Jacelon_stabilization` | `TraceIdealTransportSupport` | `OAI.Analysis.TraceCone.IdealTransport` |
| `303_Weak_pure_infiniteness_and_Cuntz_algebra_absorptio` | `ExactInfiniteness`, `IndividualStrongInfiniteness` | `OAI.Analysis.WeakInfiniteness.Main`, `OAI.Analysis.CStarAlgebra.PureInfiniteness.Main` |
| `307_Failure_of_rational_injectivity_for_maximal_coarse` | `CoarseAssembly` | `OAI.Topology.CoarseAssembly` |
| `312_The_Grothendieck_homotopy_hypothesis` | `GrothendieckElementaryExpansion` | `OAI.CategoryTheory.Globular.Main` |
| `317_Thomason_model_structures_in_all_strict_higher_dim` | `ThomasonModelStructures` | `OAI.CategoryTheory.Thomason.RankedFaithfulness` |
| `322_Tingley_s_sphere_isometry_problem` | `TingleySphereIsometry` | `OAI.Analysis.SphereIsometry.Main` |
| `323_Independence_of_the_separable_quotient_problem` | `SeparableQuotientNegative` | `OAI.Analysis.SeparableQuotients.Main` |
| `324_Lipschitz_equivalent_Banach_spaces_need_not_be_lin` | `C0Absorption`, `LipschitzEquivalence` | `OAI.Analysis.C0Absorption.Main`, `OAI.Analysis.LipschitzEquivalence.Main` |
| `325_The_complete_Crouzeix_conjecture` | `CompleteCrouzeix`, `CrouzeixHilbert`, `DirectCrouzeix`, `HilbertCrouzeix`, `StructuralCrouzeix` | `OAI.Analysis.NumericalRange.Main`, `OAI.Analysis.Crouzeix.Main`, `OAI.Analysis.DirectCrouzeix.Main`, `OAI.Analysis.HilbertCrouzeix.Main`, `OAI.Analysis.StructuralCrouzeix.Endpoint` |
| `326_The_cotype_cotype_conjecture_under_the_approximati` | `Cotype` | `OAI.Analysis.Cotype.Main` |
| `327_Markov_type_characterizes_superreflexivity` | `MarkovType` | `OAI.Analysis.MarkovType.Main` |
| `328_Nonexpansive_fixed_points_in_reflexive_Banach_spac` | `ReflexiveFixedPoints` | `OAI.Analysis.Nonexpansive.Main` |
| `329_A_counterexample_to_metric_entropy_duality` | `MetricEntropyDuality` | `OAI.Analysis.MetricEntropy.Main` |
| `330_A_uniformly_discrete_counterexample_to_bounded_app` | `DiscreteLipschitzFree`, `RealL1Renorming` | `OAI.Analysis.LipschitzFree.Main`, `OAI.Analysis.LipschitzFree.Renorming` |
| `331_Reflexive_midpoint_convexity_and_diamond_distortio` | `BoundedTreePotentials`, `DaugavetModuli`, `DiamondDistortion`, `ForestSpace`, `IndependentProducts`, `MidpointLenses`, `RecursivePotentials` | `OAI.Analysis.TreePotential.Main`, `OAI.Analysis.Daugavet.Main`, `OAI.Analysis.DiamondDistortion.Descent`, `OAI.Analysis.ForestSpace.Main`, `OAI.Analysis.ProductSpaces.Main`, `OAI.Analysis.SegmentLenses.Main`, `OAI.Analysis.RecursivePotentials.Challenge` |
| `333_Smooth_isometric_immersions_of_surfaces_into_sup_4` | `SurfaceImmersion` | `OAI.Geometry.SurfaceImmersion.Main` |
| `334_A_smooth_surface_metric_with_no_local_isometric_im` | `IsometricImmersion` | `OAI.Geometry.IsometricImmersion.Main` |
| `337_Sharp_Cartan_Hadamard_isoperimetry_and_rigidity` | `FillingCoefficient`, `SharpCAT0Filling` | `OAI.Geometry.IntegralFillings.Main`, `OAI.Geometry.CAT0Fillings.Main` |
| `342_Donaldson_s_tamed_to_compatible_conjecture` | `TamingCompatibility` | `OAI.Geometry.TamingCompatibility.Main` |
| `343_Symplectic_ball_packing_in_higher_dimensions` | `BallPacking`, `BallPackingNecessity` | `OAI.Geometry.BallPacking.Main`, `OAI.Geometry.BallPacking.Necessity.Main` |
| `347_Counterexamples_to_stable_Morse_and_strong_Arnold_` | `ArnoldCounterexample` | `OAI.Geometry.Arnold.Main` |
| `350_Yau_s_nodal_bounds_surfaces_and_higher_dimensions` | `NodalLength`, `SmoothYau`, `YauCounterexample` | `OAI.Analysis.NodalLength.Main`, `OAI.Geometry.SmoothYau.Main`, `OAI.Geometry.NodalSets.Main` |
| `353_Affine_Bernstein_rigidity_through_dimension_nine_a` | `AffineBernstein` | `OAI.Analysis.AffineBernstein.Main` |
| `354_The_isoperimetric_profile_of_the_cubic_three_torus` | `CubicTorus` | `OAI.Geometry.CubicTorus.Main` |
| `356_Gigli_s_characterization_of_Alexandrov_curvature` | `WeakHessian` | `OAI.Geometry.WeakHessian.Main` |
| `358_A_three_manifold_without_conjugate_points_or_nonpo` | `ConjugatePoints` | `OAI.Geometry.ConjugatePoints.ThreeManifold` |
| `359_Negative_K_hler_curvature_without_bounded_holomorp` | `PinchedKahler` | `OAI.Geometry.Kahler.Main` |
| `360_Weak_MTW_curvature_gives_convexity_and_regular_opt` | `BiholderTransport`, `WeakMTWGlobalSupport` | `OAI.Analysis.BiholderTransport.Main`, `OAI.Geometry.WeakMTW.Main` |
| `361_Failure_of_integer_degree_harmonic_dimension_compa` | `HarmonicGrowth` | `OAI.Geometry.HarmonicGrowth.Main` |
| `362_Global_smoothness_for_relativistic_Vlasov_Maxwell` | `VlasovMaxwell` | `OAI.Analysis.VlasovMaxwell.Main` |
| `363_Nonuniqueness_with_local_conservation_for_the_hard` | `BoltzmannNonuniqueness` | `OAI.MathematicalPhysics.Boltzmann.Main` |
| `365_Joint_metric_and_connection_recovery_from_one_boun` | `Conductivity` | `OAI.Analysis.Conductivity.Main` |
| `367_The_critical_dimension_for_the_one_phase_Bernoulli` | `BernoulliNonflatInSeven` | `OAI.Analysis.BernoulliCone.Main` |
| `369_The_hot_spots_conjecture_for_simply_connected_plan` | `HotSpots` | `OAI.Analysis.HotSpots.Main` |
| `370_The_Lane_Emden_and_H_non_Lane_Emden_conjectures` | `HenonEmden` | `OAI.Analysis.HenonEmden.Main` |
| `372_Global_uniqueness_in_smooth_isotropic_elasticity` | `ElasticityUniqueness` | `OAI.MathematicalPhysics.Elasticity.Uniqueness` |
| `373_Nonattainment_of_the_three_marginal_Coulomb_Monge_` | `CoulombCounterexample` | `OAI.Analysis.CoulombTransport.Main` |
| `374_Sharp_one_third_stability_of_Brenier_maps` | `Brenier` | `OAI.Analysis.Brenier.Stability` |
| `376_Universal_computation_in_forced_Navier_Stokes_flow` | `BalancedBoxRouting`, `BalancedThreeStack`, `ForcedNavierStokesComputation`, `NavierStokesAlternating`, `NavierStokesVelocity`, `SolenoidalSheetPrograms` | `OAI.Analysis.BoxTransport.Routing`, `OAI.MathematicalPhysics.NavierStokes.BalancedTransport.MainResult`, `OAI.MathematicalPhysics.NavierStokes.BalancedTransport.MainResult`, `OAI.MathematicalPhysics.AlternatingFlow.Development`, `OAI.MathematicalPhysics.NavierStokes.VelocityDetection.Main`, `OAI.MathematicalPhysics.SheetFlows.SheetProgram` |
| `378_The_Exponential_Time_Hypothesis_is_False` | `SubexponentialSAT` | `OAI.Algorithms.SubexponentialSAT.Main` |
| `379_Euclidean_tensor_geometry_and_its_applications_to_` | `MatrixExponent`, `UniformFourier` | `OAI.LinearAlgebra.SpectralBooks.ExactExponent`, `OAI.Computability.FourierTransform.Main` |
| `380_Strongly_polynomial_time_linear_programming` | `Hirsch`, `LinearProgramming` | `OAI.Geometry.Hirsch.Main`, `OAI.Optimization.LinearProgramming.Optimization` |
| `381_Exotic_four_spheres_and_the_smooth_Poincar_conject` | `SmoothPoincare` | `OAI.Geometry.SmoothPoincare` |
| `382_Arithmetic_tensor_geometry_periods_and_transcenden` | `AlgebraicIndependenceEPi`, `AlgebraicIndependenceExpPi`, `ComplexLogarithms`, `CurvePeriodApproximation`, `CurvePeriodSubspace`, `ExponentialPowers`, `HoffmanBasis`, `PadicLogarithms`, `PiPolynomialApproximation`, `RiemannZetaValues`, `TranscendentalExpExp`, `ZagierMZV` | `OAI.NumberTheory.Transcendence.Exponential.EulerPi`, `OAI.NumberTheory.Transcendence.Exponential.EulerPi`, `OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods`, `OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace`, `OAI.NumberTheory.Transcendence.Exponential.Powers`, `OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis`, `OAI.NumberTheory.Transcendence.PadicLogarithms.AlgebraicIndependence`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation`, `OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues`, `OAI.NumberTheory.Transcendence.Exponential.Powers`, `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV` |
| `383_Diophantine_problems` | `ClassicalABC`, `EffectiveABC`, `EffectiveVojta`, `MinimalFourTermException`, `SharpHigherABC`, `TruncatedVojta`, `UnboundedVojta` | `OAI.NumberTheory.ABC.Main`, `OAI.NumberTheory.ABC.Effective.Main`, `OAI.NumberTheory.EffectiveVojta.SolverTheorems`, `OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException`, `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc`, `OAI.NumberTheory.Vojta.Main`, `OAI.NumberTheory.Vojta.Unbounded.RelativeTruncatedHeight` |
| `384_The_extended_Riemann_hypothesis_for_Dedekind_zeta_` | `ExtendedRiemannHypothesis`, `HeckeArtin` | `OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Main` |
| `385_Beal_s_conjecture_and_powerful_progressions` | `Beal`, `FermatLastTheorem` | `OAI.NumberTheory.Beal.GCD`, `OAI.NumberTheory.Beal.FermatLastTheorem` |
| `386_BSD_Sha_and_Tate_conjecture_December_19_2026` | `BSD`, `FunctionFieldBSD`, `ShaAV`, `ShaFiniteness`, `TateDivisorsSurface` | `OAI.NumberTheory.BSD.WeakBSD`, `OAI.AlgebraicGeometry.FunctionFieldBSD.Comparator` *(with inline `u_pow_adic` fix in `SelmerFiltrations/Grid.lean`)*, `OAI.NumberTheory.ShaAV.Comparator`, `OAI.NumberTheory.ShaFiniteness.Comparator` |
| `misc` | `MatrixFields`, `YamabeFamily` | `OAI.LinearAlgebra.MatrixFields.Main`, `OAI.Yamabe.Family` |

---

### 3. [`ExoticFourSphere/`](ExoticFourSphere/) (Full `lake build` Passed — `15,127` Jobs, `leanprover/lean4:v4.33.1`)
Machine-checked Lean 4 counterexample to the smooth four-dimensional Poincaré conjecture (`manolesc/ExoticFourSphere`, produced by Levent Alpöge / Claude using $SU(2) \times SU(2) \times U(1) \times U(1)$ monopole invariants across **6,421** `.lean` modules; full `15,127`-job `lake build` verified locally with exit code `0`).

---

### 4. [`resolutionOfSingularities/`](resolutionOfSingularities/) (All 10 Targets + Axiom Verification Passed — `73,597` Jobs, `leanprover/lean4:v4.37.0-rc1`)
Machine-checked Lean 4 proofs of resolution of singularities and semistable reduction in positive, mixed ($\mathrm{Spec}\,\mathbb{Z}$), and zero characteristic (`riccardobrasca/resolutionOfSingularities` @ `31c5631b`, **38,417** `.lean` modules). All 9 default Lake targets (`Desingularization`, `LargeCharacteristic`, `Together`, `WeakFactorizationAndEmbedded`, `WeakFactorisation`, `FunctorialOverPerfectFields`, `FunctorialOverIntegers`, `Foliation`, `ResolutionCharZero`) plus `ResolutionComparator` and `lake env lean Verification/FormalConjecturesResolution.lean` passed locally with exit code `0`, confirming `'FormalConjecturesResolution.resolution_of_singularities' depends on axioms: [propext, Classical.choice, Quot.sound]`.

---

### 5. [`formal-papers/`](formal-papers/) (All `43,521 / 43,521` `PaperLib` Modules Verified + `@[megatheorem]` Inventory, `leanprover/lean4:v4.36.0`)
Machine-checked Lean 4 reusable mathematical library (`PaperLib`) from `google-deepmind/formal-papers` @ `6fbdced1b` (Apache-2.0; original copyright & `LICENSE` preserved; built atop `Mathlib`, `TauCeti`, `cslib`, and `cslib-frontier` at `v4.36.0` with `warn.sorry = true` and `warningAsError = true`):

* **Verified Modules:** **43,521 / 43,521** `PaperLib` `.lean` modules (`100%` `.olean` verification: `43,500` prebuilt cache modules unpacked & checked + `21` newly merged modules in `PaperLib.Combinatorics.PlanarDistance.*`, `PaperLib.SetTheory.Cardinal.ClubGuessing`, and `PaperLib.SetTheory.Pcf.*` compiled locally with exit code `0`).
* **Zero-Declaration Modules (Neither `megatheorem` Nor `@[megatheorem_corollary]`):** **43,271** `PaperLib` modules (`99.43%`, computed as `43,521 - 250` where `250` is the union of the `153` `megatheorem` modules and `233` `@[megatheorem_corollary]` modules inside `PaperLib/`).
* **Recorded `@[megatheorem]` Dependencies (full per-declaration ledger in [`formal-papers/MEGATHEOREMS.md`](formal-papers/MEGATHEOREMS.md)):**
  * **`187` `megatheorem` declarations** (grep-matched `^\s*megatheorem\s+[A-Za-z_]` in `formal-papers/`, excluding docstring prose `via`, `pillars`, `across`; backed by monomorphic `private axiom <thm>.megatheoremAx` constants) across **`153` modules**, plus **`1,649` `@[megatheorem_corollary]` lines** across **`235` modules** (`1,643` across `233` `PaperLib/` files; the other 2 files are `scripts/Axioms.lean` and `scripts/runLinter.lean`).
  * **Breakdown by `PaperLib` domain:** `NumberTheory` (45), `Analysis` (28), `GroupTheory` (24), `Combinatorics` (18), `Geometry` (14), `Probability` (12), `Topology` (9), `AlgebraicGeometry` (6), `Computability` (5), `Dynamics` (5), `RingTheory` (4), `Algebra` (3), `AlgebraicTopology` (3), `KnotTheory` (3), `RepresentationTheory` (3), `MeasureTheory` (2), `FieldTheory` (1), `LowDimTopology` (1), `Optimization` (1).
  * *Note on monolithic all-import audit:* Importing all 43,521 modules into one environment hits one upstream typeclass instance diamond (`Matrix.instNonUnitalCFCMatrix` defined in both `PaperLib.Analysis.Matrix.SpectralPseudoinverse` and `PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky`); each module compiles and verifies cleanly in its own dependency cone.

---

### 6. Riemann Hypothesis & Generalized Riemann Hypothesis (`grh-lean/`, `riemann-hypothesis/`, `schoenfeld-rh-lean/`)
All four Lake builds and `#print axioms` checks passed locally with exit code `0`, confirming every headline theorem depends solely on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`, `0` `sorry` outside standalone `Challenge.lean` files):

| Directory | Upstream Source | Toolchain | `.lean` Files | Verified Theorems & Jobs |
|---|---|---|---|---|
| [`grh-lean/grh-compact/`](grh-lean/grh-compact) | `lsernau/grh-lean` @ `72fead1` (Levent Alpöge / Anthropic / Claude, ~76k LoC compact edition) | `leanprover/lean4:v4.35.0` | 796 | `riemannHypothesis` (Mathlib `RiemannHypothesis`), `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive` (`9,843` jobs + `PrintAxioms.lean`) |
| [`grh-lean/grh/`](grh-lean/grh) | `lsernau/grh-lean` @ `72fead1` (Levent Alpöge / Anthropic / Claude, ~300k LoC readable edition) | `leanprover/lean4:v4.35.0` | 805 | Same 5 RH & Dirichlet $L$-function GRH theorems (`9,852` jobs + `PrintAxioms.lean`) |
| [`riemann-hypothesis/`](riemann-hypothesis) | `leanprover-community/riemann-hypothesis` @ `6825a87` (Lean community refactored RH & GRH + `formal-conjectures` comparator) | `leanprover/lean4:v4.37.0` | 827 | Same 5 RH & Dirichlet $L$-function GRH theorems built against Mathlib + TauCeti `v4.37.0` (`31,853` jobs + `PrintAxioms.lean`) |
| [`schoenfeld-rh-lean/`](schoenfeld-rh-lean) | `AndrewVSutherland/schoenfeld-rh-lean` @ `0e52d7b` (Andrew V. Sutherland, MIT) | `leanprover/lean4:v4.35.0` | 90 | `schoenfeld_strict_bound_iff_riemannHypothesis`: $(\forall x \ge 73.2,\; |\psi(x) - x| < \sqrt{x}\log^2 x / (8\pi)) \iff \mathrm{RiemannHypothesis}$ (`9,133` jobs + `#print axioms`) |

---

### 7. [`formal-papers-periods/`](formal-papers-periods/) (2213 Standalone Papers / 17492 `.lean` Modules Verified Across 36 Period Repositories, `leanprover/lean4:v4.36.0`)
Standalone Lean 4 formalizations of historical and modern mathematical & computer science works from `google-deepmind/formal-papers-<period>` (`pre1500`–`2020` currently pushed; Apache-2.0; original `LICENSE`, `README.md`, and `formalization.yaml` preserved; compiled locally with `warn.sorry = true` and `warningAsError = true` against `PaperLib` @ `73c76b4ba558` — **30** period repositories 100% complete so far). Note: **518 of the 2,213 papers** contain modules named `Errata`, `Refutation`, or `Counterexample` (formal refutations/corrections of the source paper rather than proofs of it), which the period `README.md` files do not state.

| Period Repository | Verified Papers | Verified `.lean` Modules | Upstream-Declared Axiom Profile (`formalization.yaml`, not `#print axioms`) |
|---|---|---|---|
| [`formal-papers-pre1500/`](formal-papers-periods/formal-papers-pre1500) | 1 / 1 (100% Complete) | 1 | 1 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1500s/`](formal-papers-periods/formal-papers-1500s) | 1 / 1 (100% Complete) | 1 | 1 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1600s/`](formal-papers-periods/formal-papers-1600s) | 2 / 2 (100% Complete) | 2 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1700s/`](formal-papers-periods/formal-papers-1700s) | 1 / 1 (100% Complete) | 1 | 1 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1800s/`](formal-papers-periods/formal-papers-1800s) | 1 / 1 (100% Complete) | 1 | 1 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1900s/`](formal-papers-periods/formal-papers-1900s) | 2 / 2 (100% Complete) | 2 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1910s/`](formal-papers-periods/formal-papers-1910s) | 2 / 2 (100% Complete) | 2 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1920s/`](formal-papers-periods/formal-papers-1920s) | 1 / 1 (100% Complete) | 1 | 1 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1930s/`](formal-papers-periods/formal-papers-1930s) | 3 / 3 (100% Complete) | 4 | 3 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1940s/`](formal-papers-periods/formal-papers-1940s) | 2 / 2 (100% Complete) | 5 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1950s/`](formal-papers-periods/formal-papers-1950s) | 3 / 3 (100% Complete) | 3 | 3 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1960s/`](formal-papers-periods/formal-papers-1960s) | 1 / 1 (100% Complete) | 1 | 1 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1970s/`](formal-papers-periods/formal-papers-1970s) | 1 / 1 (100% Complete) | 1 | 1 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1980s/`](formal-papers-periods/formal-papers-1980s) | 2 / 2 (100% Complete) | 8 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-1990s/`](formal-papers-periods/formal-papers-1990s) | 2 / 2 (100% Complete) | 9 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2000/`](formal-papers-periods/formal-papers-2000) | 2 / 2 (100% Complete) | 11 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2001/`](formal-papers-periods/formal-papers-2001) | 1 / 1 (100% Complete) | 17 | 1 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2002/`](formal-papers-periods/formal-papers-2002) | 2 / 2 (100% Complete) | 9 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2003/`](formal-papers-periods/formal-papers-2003) | 1 / 1 (100% Complete) | 5 | 1 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2004/`](formal-papers-periods/formal-papers-2004) | 2 / 2 (100% Complete) | 12 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2005/`](formal-papers-periods/formal-papers-2005) | 2 / 2 (100% Complete) | 13 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2006/`](formal-papers-periods/formal-papers-2006) | 2 / 2 (100% Complete) | 15 | 2 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2007/`](formal-papers-periods/formal-papers-2007) | 3 / 3 (100% Complete) | 20 | 3 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2008/`](formal-papers-periods/formal-papers-2008) | 43 / 43 (100% Complete) | 314 | 42 standard-only / 1 with `PaperLib` megatheorems |
| [`formal-papers-2009/`](formal-papers-periods/formal-papers-2009) | 61 / 61 (100% Complete) | 489 | 60 standard-only / 1 with `PaperLib` megatheorems |
| [`formal-papers-2010/`](formal-papers-periods/formal-papers-2010) | 70 / 73 (In Progress) | 627 | 70 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2011/`](formal-papers-periods/formal-papers-2011) | 59 / 59 (100% Complete) | 454 | 58 standard-only / 1 with `PaperLib` megatheorems |
| [`formal-papers-2012/`](formal-papers-periods/formal-papers-2012) | 102 / 102 (100% Complete) | 728 | 102 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2013/`](formal-papers-periods/formal-papers-2013) | 109 / 109 (100% Complete) | 726 | 109 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2014/`](formal-papers-periods/formal-papers-2014) | 123 / 123 (100% Complete) | 1005 | 122 standard-only / 1 with `PaperLib` megatheorems |
| [`formal-papers-2015/`](formal-papers-periods/formal-papers-2015) | 140 / 140 (100% Complete) | 1106 | 139 standard-only / 1 with `PaperLib` megatheorems |
| [`formal-papers-2016/`](formal-papers-periods/formal-papers-2016) | 120 / 121 (In Progress) | 944 | 120 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2017/`](formal-papers-periods/formal-papers-2017) | 147 / 149 (In Progress) | 1179 | 144 standard-only / 3 with `PaperLib` megatheorems |
| [`formal-papers-2018/`](formal-papers-periods/formal-papers-2018) | 209 / 214 (In Progress) | 1740 | 209 standard-only / 0 with `PaperLib` megatheorems |
| [`formal-papers-2019/`](formal-papers-periods/formal-papers-2019) | 300 / 307 (In Progress) | 2506 | 297 standard-only / 3 with `PaperLib` megatheorems |
| [`formal-papers-2020/`](formal-papers-periods/formal-papers-2020) | 690 / 705 (In Progress) | 5530 | 686 standard-only / 4 with `PaperLib` megatheorems |

---

### 8. Additional Verified Landmark Libraries & Proofs (`TauCeti/`, `pfr/`, `ten-proofs/`, `NavierStokesAndEuler/`, `Weil/`, `navier-stokes/`, `fermats-last-theorem/`)

| Directory | Upstream Source | Toolchain | `.lean` Files | Verified Scope & Jobs |
|---|---|---|---|---|
| [`TauCeti/`](TauCeti) | `TauCetiProject/TauCeti` @ `ee9a02b7a` (Lean FRO & Mathlib Initiative Layer-2 AI-authored mathematics library, Apache-2.0) | `leanprover/lean4:v4.37.0` | 73,927 | Full `TauCeti` reusable library downstream of Mathlib (`164,136` jobs, exit `0`). Source scans of `TauCeti/TauCeti/`: `0` `native_decide`, `0` code-level `sorry`/`admit` tokens, `0` non-comment `axiom` declarations (the 33 grep hits are docstring prose). Full `lake exe axioms` ran `phase audit-import` + `phase audit-duplicates` (exit `1` on compiler-synthesized `.match_N.congr_eq_M` duplicates). Also installed globally via `~/.lake/config.toml` & `tauceti-lean`. |
| [`pfr/`](pfr) | `teorth/pfr` @ `eccd919` (Terence Tao et al., Polynomial Freiman–Ruzsa Conjecture / Marton's Conjecture, Apache-2.0) | `leanprover/lean4:v4.37.0-rc2` | 74 | Marton's conjecture in characteristic 2 (exponents 12 & 9), bounded-torsion abelian PFR, weak PFR over $\mathbb{Z}$, and Shannon entropy Ruzsa inequalities (`6,598` cache-warm jobs / `7,283` cold build, exit `0`). Note: `defaultTargets` includes `PFRPalomar.Challenge` (6 deliberate `sorry`s at `PFRPalomar/Challenge.lean:73,88,103,119,130,135` per the Comparator convention) and `lakefile.toml:16` sets `warn.sorry = false`. |

| [`ten-proofs/`](ten-proofs) | `openai/ten-proofs` @ `94bc0fe` (OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*) | `leanprover/lean4:v4.32.0` | 23 | All 10 results (`SpherePacking`, `MetricCodes`, `NonSoficGroup`, `ConnesRigidity`, `Permanent`, `QuantumParallelRepetition`, `GapCVP`, `EhrhartVolumeInequality`, `MulticolorTriangleRamsey`, `CompactnessAndDegeneracy`; `8,666` jobs, exit `0`). |
| [`NavierStokesAndEuler/`](NavierStokesAndEuler) | `openai/NavierStokesAndEuler` @ `f9e8bc5` (OpenAI, *Finite time blowup for Navier–Stokes and Euler equations*) | `leanprover/lean4:v4.34.0-rc2` | 2659 | `NavierStokes.Comparator.navier_stokes_breakdown_R3`, `navier_stokes_breakdown_periodic`, `Euler.euler_breakdown_R3`, `exists_compact_smooth_euler_singularity` (`11,424` jobs, exit `0`; all 4 theorems verified `[propext, Classical.choice, Quot.sound]` only). |
| [`Weil/`](Weil) | `AxiomMath/Weil` @ `27cdb20` (AxiomMath, *The Weil Conjectures in Lean*, Apache-2.0) | `leanprover/lean4:v4.34.0-rc2` | 980 | All 4 Weil conjectures (rationality, functional equation, Deligne's theorem / RH over finite fields, Betti-number comparison via étale cohomology; exit `0`). |
| [`navier-stokes/`](navier-stokes) | `tristanbuckmaster/navier-stokes` @ `ad53419` (L. Alpöge & T. Buckmaster, *Finite-time blow-up for the Navier–Stokes equations*) | `leanprover/lean4:v4.33.1` | 2271 | Finite-time blow-up for the 3D Navier–Stokes equations (`10,987` jobs, exit `0`). |
| [`fermats-last-theorem/`](fermats-last-theorem) | `anthropics/fermats-last-theorem` @ `6e837e75` (Anthropic, *Fermat's Last Theorem*, Apache-2.0; original `LICENSE`, `NOTICE`, and `ATTRIBUTION.md` preserved) | `leanprover/lean4:v4.33.1` | 60,478 | Full `lake build` of Fermat's Last Theorem via Frey curve, Langlands–Tunnell, modular curves, and modularity lifting (`34,337` final-pass jobs, exit `0`). |
