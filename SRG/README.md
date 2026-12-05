# SRG — Original Lean 4 & Mathlib Formalizations (Stratum Research Group)

* **Author & Discovery:** **Nicholas Charles Mynhardt** (**Stratum Research Group**)
* **Toolchain:** `leanprover/lean4:v4.33.1` + Mathlib (`lakefile.lean`, `lake-manifest.json`, `lean-toolchain` included)
* **Hygiene:** `0` `sorry`, `0` custom `axiom` declarations (standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only).

---

## 1. Core IMF Modules (`IMF/`, 22 Modules)

### Polytope, Cross-Polytope & Lattice Quantization
* [`AsymptoticPolytopeBounds.lean`](IMF/AsymptoticPolytopeBounds.lean) — Asymptotic bounds for high-dimensional polytope quantization cells.
* [`FixedPointQuantizationSpec.lean`](IMF/FixedPointQuantizationSpec.lean) — Fixed-point arithmetic & quantization error specifications.
* [`GossetAndHoneycombSpec.lean`](IMF/GossetAndHoneycombSpec.lean) — $E_8$ Gosset polytope and honeycomb Voronoi cell geometry.
* [`LeechLatticeSpec.lean`](IMF/LeechLatticeSpec.lean) — 24D Leech lattice ($\Lambda_{24}$, kissing number $196{,}560$) routing & norm invariants.
* [`NestedHypercubeCell.lean`](IMF/NestedHypercubeCell.lean) — Nested hypercube cell decomposition for hierarchical quantization.
* [`Polydecakon14DSpec.lean`](IMF/Polydecakon14DSpec.lean) — 14D Polydecakon polytope quantization specification.
* [`PolydokonSpec.lean`](IMF/PolydokonSpec.lean) — Polydokon polytope geometry & bounds.
* [`RussianDollCrossPolytopeSpec.lean`](IMF/RussianDollCrossPolytopeSpec.lean) — Nested Matryoshka cross-polytope ($\beta_8$) shell specification.

### Lie-Algebraic Memory, Symplectic Geometry & Optimization
* [`CutRSIAdamW.lean`](IMF/CutRSIAdamW.lean) — Cut-algebra / recursive self-improvement AdamW step invariants.
* [`RiemannianAdamW.lean`](IMF/RiemannianAdamW.lean) — Riemannian manifold AdamW optimization invariants.
* [`SymplecticClutchSpec.lean`](IMF/SymplecticClutchSpec.lean) — Symplectic clutch / $\mathrm{Sym}^2 \oplus \bigwedge^2$ coupling specification.

### Cognitive Architecture, Epistemic Soundness & Complexity
* [`ArchitecturalInvariants.lean`](IMF/ArchitecturalInvariants.lean) — Core IMF system architectural invariants.
* [`Architecture70BSpec.lean`](IMF/Architecture70BSpec.lean) — 70B-scale parameter/memory footprint & quantization budget spec.
* [`CognitiveFlowSpec.lean`](IMF/CognitiveFlowSpec.lean) — Formally verified 5-phase cognitive flow state machine.
* [`EpistemicSoundnessSpec.lean`](IMF/EpistemicSoundnessSpec.lean) — 4-state deductive epistemic soundness & provenance invariants.
* [`ETHUncrossingSpec.lean`](IMF/ETHUncrossingSpec.lean) — ETH-guided uncrossing / cut-selection specification.
* [`ETHUncrossingParallelNormSpec.lean`](IMF/ETHUncrossingParallelNormSpec.lean) — Parallel norm preservation for ETH uncrossing.
* [`NestedAutonomousEvolution.lean`](IMF/NestedAutonomousEvolution.lean) — Nested autonomous evolution loop invariants.
* [`SpeculativeAcceptanceSpec.lean`](IMF/SpeculativeAcceptanceSpec.lean) — Speculative decoding acceptance probability & distribution preservation.
* [`UnifiedIntegerPrecisionETH.lean`](IMF/UnifiedIntegerPrecisionETH.lean) — Unified integer-precision ETH bounds.

### Hardware & Container Specifications
* [`HardwareFusedDequantSpec.lean`](IMF/HardwareFusedDequantSpec.lean) — Fused dequantization kernel arithmetic invariants.
* [`IMFFileFormatSpec.lean`](IMF/IMFFileFormatSpec.lean) — `.imf` binary container layout & header invariants.

---

## 2. Supporting Discovery & Monograph Proofs (`SRG/`, 20 Modules)

* [`CayleyNormPreservation.lean`](CayleyNormPreservation.lean) — Euclidean norm preservation under rational Cayley transform.
* [`CayleyUnitarityProof.lean`](CayleyUnitarityProof.lean) — Unitarity / orthogonality of Cayley-transformed antisymmetric generators.
* [`ComplexityFoundations.lean`](ComplexityFoundations.lean) — Foundational complexity bounds for IMF primitives.
* [`ContinuousCrossingBounds.lean`](ContinuousCrossingBounds.lean) — Continuous crossing & separation bounds.
* [`DiscreteToContinuousBridge.lean`](DiscreteToContinuousBridge.lean) — Rigorous discrete-to-continuous embedding bridge.
* [`DualQuaternionLieBracketProof.lean`](DualQuaternionLieBracketProof.lean) — Lie bracket closure for dual-quaternion kinematics.
* [`DualQuaternionMomentumProof.lean`](DualQuaternionMomentumProof.lean) — Momentum conservation in dual-quaternion state spaces.
* [`GyroassociativeBracketProof.lean`](GyroassociativeBracketProof.lean) — Gyroassociative bracket identities on hyperbolic manifolds.
* [`GyrovectorCurvatureProof.lean`](GyrovectorCurvatureProof.lean) — Curvature bounds on Ungar gyrovector manifolds.
* [`GyrovectorHolonomyProof.lean`](GyrovectorHolonomyProof.lean) — Holonomy identities on gyrovector spaces.
* [`LeechSpherePackingProof.lean`](LeechSpherePackingProof.lean) — 24D Leech lattice sphere-packing density & minimal vector proofs.
* [`OrthoplexVolumeConservationProof.lean`](OrthoplexVolumeConservationProof.lean) — Cross-polytope (orthoplex) volume conservation under orthogonal flows.
* [`PolytopeBarycentric.lean`](PolytopeBarycentric.lean) — Barycentric coordinate & convex-hull invariants for polytope cells.
* [`PvsNPDecomposition.lean`](PvsNPDecomposition.lean) — Structural decomposition lemmas for P vs NP / circuit lower bounds.
* [`RecursiveSelfImprovementETH.lean`](RecursiveSelfImprovementETH.lean) — ETH-bounded recursive self-improvement invariants.
* [`RingMagnetNeutralPlaneProof.lean`](RingMagnetNeutralPlaneProof.lean) — Neutral-plane symmetry & field invariants for ring-magnet geometry.
* [`SymplecticGeodesicProof.lean`](SymplecticGeodesicProof.lean) — Symplectic geodesic flow preservation.
* [`SymplecticPhaseVolumeProof.lean`](SymplecticPhaseVolumeProof.lean) — Liouville / symplectic phase-space volume preservation.
* [`TrialityInvarianceProof.lean`](TrialityInvarianceProof.lean) — $\mathrm{Spin}(8)$ triality invariance proofs.
* [`UnbiasedQuantizationProof.lean`](UnbiasedQuantizationProof.lean) — Unbiased stochastic/lattice quantization expectation proofs.
