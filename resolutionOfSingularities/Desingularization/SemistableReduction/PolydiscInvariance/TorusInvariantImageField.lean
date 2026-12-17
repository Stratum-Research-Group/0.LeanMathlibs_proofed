import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.FamiliesOfTorusInvariantData
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.TorusInvariantFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem imageField_properties_of_torusInvariantData {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω]
    [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {j n : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
    (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K) (Ps : List (LocalPresentation k K)) (P : K →ₐ[k] Ω)
    (hMonomialChartUniformization : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n) (h2 : IntermediateFieldEssFiniteType k) (h5 : LocalUniformizationOfValuedFunctionFields k n) (h6 : LocalUniformizationGaussExtension k) (h7 : GaussBoundOfTorusInvariant k)
    (h8 : MinimalCenteredSubalgebraOfTorusInvariantData k) (hS : TorusInvariantData K₀ χ η A R₀ Ps) (hn : Algebra.trdeg k K₀ ≤ n) (hP : IsIsometricEmbedding η P)
    (htr : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) :
    IsImageField P (adjoinTuple (K₀.map P) (fun i => P (χ i))) ∧ HasLocalMonomialization (normValuation Ω) (adjoinTuple (K₀.map P) (fun i => P (χ i))) ∧
      Algebra.EssFiniteType k (K₀.map P) ∧ AlgebraicIndependent (K₀.map P) (fun i => P (χ i)) ∧
      HasLocalMonomializationAtAllEmbeddings (normValuation Ω) (K₀.map P) ∧ Algebra.trdeg k (adjoinTuple (K₀.map P) (fun i => P (χ i))) < Cardinal.aleph0 ∧
      IsAffineModel (normValuation Ω) (adjoinTuple (K₀.map P) (fun i => P (χ i))) (A.map P) := by
  obtain ⟨hK, -, -, -, hle, -⟩ := h8 K₀ χ η A R₀ Ps hS
  obtain ⟨hL, hG, hEL⟩ := image_hasLocalMonomialization_of_isIsometricEmbedding k K₀ χ η A R₀ Ps P hMonomialChartUniformization h2 h5 h6 h7 h8 hS hn hP
  have hK₀ : Algebra.EssFiniteType k K₀ := h2 hK K₀
  have hK₀' : Algebra.EssFiniteType k (K₀.map P) :=
    (Algebra.EssFiniteType.iff_of_algEquiv (IntermediateField.equivMap K₀ P)).1 hK₀
  have hn' : Algebra.trdeg k (K₀.map P) ≤ n := by
    rw [← (IntermediateField.equivMap K₀ P).trdeg_eq]
    exact hn
  have hne : ∀ i, P (χ i) ≠ 0 := fun i => (map_ne_zero P).2 (hS.vars.1.ne_zero i)
  exact ⟨hL, hEL, hK₀', GaussTupleEmbedding.algebraicIndependent_of_isGaussTuple hG (fun i => nnnorm_ne_zero_iff.2 (hne i)),
    h5 htr hMonomialChartUniformization (K₀.map P) hK₀' hn', trdeg_lt_alephZero_of_isImageField P _ hL hK,
    GaussTupleEmbedding.isAffineModel_map hP hL A hS.fg hle hS.frac⟩

theorem isFullValuation_of_isInvariantUnderBall {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω]
    [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] (η : Desingularization.LogRegularModels.SeminormPoint k K) (P : K →ₐ[k] Ω)
    (L : IntermediateField k Ω) (A : Subalgebra k Ω) (hFO : FullOfInvariantBall k) (hP : IsIsometricEmbedding η P) (hL : IsImageField P L)
    (hK : Algebra.EssFiniteType k K) (hFB : IsInvariantUnderBall η) (hEL : HasLocalMonomialization (normValuation Ω) L) (hA : IsAffineModel (normValuation Ω) L A) :
    IsFullValuation (normValuation Ω) L := by
  obtain ⟨C, -, -⟩ := hEL A hA ∅ (by simp)
  exact ⟨C, hFO η P L hP hL hK hFB C⟩

theorem exists_isGaussTuple {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (hBig : LargeField k Ω)
    (L : IntermediateField k Ω) (hL : Algebra.trdeg k L < Cardinal.aleph0) (N : ℕ) :
    ∃ a : Fin N → Ω, IsGaussTuple (normValuation Ω) L.val a 1 :=
  hBig.gauss L hL N (fun _ => 1) (fun _ => one_pos)

end Desingularization.SemistableReduction.CubeTranslations.TorusInvariantFamilies
