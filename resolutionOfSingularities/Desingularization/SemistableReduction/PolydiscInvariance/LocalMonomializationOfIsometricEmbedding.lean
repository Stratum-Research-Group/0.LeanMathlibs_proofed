import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.GaussTupleImage
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

variable (k : Type u) [Field k]

theorem image_hasLocalMonomialization_of_isIsometricEmbedding [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω]
    [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {j n : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
    (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K) (Ps : List (LocalPresentation k K)) (P : K →ₐ[k] Ω)
    (hMonomialChartUniformization : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n) (h2 : IntermediateFieldEssFiniteType k) (h5 : LocalUniformizationOfValuedFunctionFields k n) (h6 : LocalUniformizationGaussExtension k) (h7 : GaussBoundOfTorusInvariant k)
    (h8 : MinimalCenteredSubalgebraOfTorusInvariantData k) (hS : TorusInvariantData K₀ χ η A R₀ Ps) (hn : Algebra.trdeg k K₀ ≤ n) (hP : IsIsometricEmbedding η P) :
    IsImageField P (adjoinTuple (K₀.map P) (fun i => P (χ i))) ∧
      IsGaussTuple (normValuation Ω) (K₀.map P).val (fun i => P (χ i)) (fun i => ‖P (χ i)‖₊) ∧
      HasLocalMonomialization (normValuation Ω) (adjoinTuple (K₀.map P) (fun i => P (χ i))) := by
  obtain ⟨hK, -, -, -, -, -⟩ := h8 K₀ χ η A R₀ Ps hS
  have htr : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := fun c hc => by
    have h := congrArg NNReal.toReal (PullbackChart.isTrivialOnBase_normValuation hP c hc)
    rw [PullbackChart.normValuation_apply] at h
    simpa using h
  have hK₀ : Algebra.EssFiniteType k K₀ := h2 hK K₀
  have hK₀' : Algebra.EssFiniteType k (K₀.map P) :=
    (Algebra.EssFiniteType.iff_of_algEquiv (IntermediateField.equivMap K₀ P)).1 hK₀
  have hn' : Algebra.trdeg k (K₀.map P) ≤ n := by
    rw [← (IntermediateField.equivMap K₀ P).trdeg_eq]; exact hn
  have hall := h5 htr hMonomialChartUniformization (K₀.map P) hK₀' hn' (K₀.map P).val
  rw [IntermediateField.fieldRange_val] at hall
  have hG := GaussTupleEmbedding.isGaussTuple_map_of_isIsometricEmbedding K₀ χ hP (h7 K₀ χ η A R₀ Ps hS)
  have hne : ∀ i, P (χ i) ≠ 0 := fun i => (map_ne_zero P).2 (hS.vars.1.ne_zero i)
  have hind := GaussTupleEmbedding.algebraicIndependent_of_isGaussTuple hG (fun i => nnnorm_ne_zero_iff.2 (hne i))
  exact ⟨GaussTupleEmbedding.isImageField_adjoinTuple_map K₀ χ hS.vars, hG, h6 (K₀.map P) (fun i => P (χ i)) htr hK₀' hind hne hG hall⟩

theorem chartsSeeingFunctionsExist_of_existsHahnEmbedding [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.AbsorbingWords.ExistsHahnEmbedding.{u}) (hMonomialChartUniformization : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n) (h1 : PointIsValuation k)
    (h2 : IntermediateFieldEssFiniteType k) (h3 : ChartOfImageComesFromChart k) (h4 : ImageChartCorrespondence k) (h5 : LocalUniformizationOfValuedFunctionFields k n) (h6 : LocalUniformizationGaussExtension k) (h7 : GaussBoundOfTorusInvariant k)
    (h8 : MinimalCenteredSubalgebraOfTorusInvariantData k) : ChartsSeeingFunctionsExist k n := by
  classical
  intro K _ _ j K₀ χ η A R₀ Ps hS hn Ψ hΨ
  obtain ⟨hK, -, -, -, hle, -⟩ := h8 K₀ χ η A R₀ Ps hS
  obtain ⟨v, hv, hvk⟩ := h1 η hS.val
  obtain ⟨κ, _, _, hκ, -, hemb⟩ := hE k
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  obtain ⟨P, hP⟩ := hemb K (GaussTupleEmbedding.finite_trdeg_of_essFiniteType hK) v hvk
  have hPi : IsIsometricEmbedding η P := ⟨hS.val, fun f => by rw [← hv f, ← hP f]; rfl⟩
  obtain ⟨hL, -, hEL⟩ := image_hasLocalMonomialization_of_isIsometricEmbedding k K₀ χ η A R₀ Ps P hMonomialChartUniformization h2 h5 h6 h7 h8 hS hn hPi
  obtain ⟨C', hD, hSe⟩ := hEL (A.map P) (GaussTupleEmbedding.isAffineModel_map hPi hL A hS.fg hle hS.frac) (Ψ.image P) (by
    intro ψ hψ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hψ
    exact ⟨(hL _).2 ⟨f, rfl⟩, (map_ne_zero P).2 fun h => hΨ (h ▸ hf)⟩)
  obtain ⟨C, hC, hR⟩ := h3 η P _ hPi hL hK C'
  obtain ⟨-, hSees, hDen⟩ := h4 η P _ C C' hPi hL hR
  exact ⟨C, hC, (hDen A).2 hD, fun ψ hψ => (hSees ψ).2 (hSe _ (Finset.mem_image_of_mem P hψ))⟩

end Desingularization.SemistableReduction.CubeTranslations
