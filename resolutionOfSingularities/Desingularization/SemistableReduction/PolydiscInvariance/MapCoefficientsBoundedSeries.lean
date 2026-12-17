import Desingularization.SemistableReduction.PolydiscInvariance.PureTranscendentalGaussTuple
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

namespace BoundedSeriesMap
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mapAlgHom_injective {σ : Type} (i : K →ₐ[k] K') :
    Function.Injective (MvPowerSeries.mapAlgHom (σ := σ) i) := by
  intro F G h
  ext d
  apply i.injective
  have := congrArg (coeff d) h
  simpa [mapAlgHom_apply, coeff_map] using this

theorem mapAlgHom_mem_polynomialSubalgebra {σ : Type} (i : K →ₐ[k] K') {F : MvPowerSeries σ K} (hF : F ∈ polynomialSubalgebra (⊤ : Subalgebra k K) σ) :
    MvPowerSeries.mapAlgHom (σ := σ) i F ∈ polynomialSubalgebra (⊤ : Subalgebra k K') σ := by
  unfold polynomialSubalgebra at hF ⊢
  have h1 : MvPowerSeries.mapAlgHom (σ := σ) i F ∈
      (Algebra.adjoin k ((fun f => (C f : MvPowerSeries σ K)) '' ((⊤ : Subalgebra k K) : Set K) ∪ Set.range X)).map
        (MvPowerSeries.mapAlgHom (σ := σ) i) := ⟨F, hF, rfl⟩
  rw [← Algebra.adjoin_image] at h1
  refine Algebra.adjoin_mono ?_ h1
  rintro z ⟨y, hy | ⟨j, rfl⟩, rfl⟩
  · obtain ⟨f, -, rfl⟩ := hy
    left
    exact ⟨i f, Algebra.mem_top, by simp [mapAlgHom_apply, map_C]⟩
  · right
    exact ⟨j, by simp [mapAlgHom_apply, map_X]⟩

theorem mapAlgHom_mem_boundedAlgebraicSeries {σ : Type} (η : Desingularization.LogRegularModels.SeminormPoint k K) (η' : Desingularization.LogRegularModels.SeminormPoint k K') (i : K →ₐ[k] K')
    (hv : ∀ f, η.v f = η'.v (i f)) (hR' : η'.R = ⊤) {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) :
    MvPowerSeries.mapAlgHom (σ := σ) i F ∈ boundedAlgebraicSeries η' σ := by
  obtain ⟨⟨t, -, ht⟩, G, hG0, hGc, hGe⟩ := hF
  refine ⟨⟨t, fun d => by rw [hR']; exact Algebra.mem_top, fun d => ?_⟩,
    G.map (MvPowerSeries.mapAlgHom (σ := σ) i : MvPowerSeries σ K →+* MvPowerSeries σ K'), ?_, ?_, ?_⟩
  · have := ht d
    rw [hv] at this
    simpa [mapAlgHom_apply, coeff_map] using this
  · exact (Polynomial.map_ne_zero_iff (mapAlgHom_injective i)).mpr hG0
  · intro n
    rw [Polynomial.coeff_map]
    exact mapAlgHom_mem_polynomialSubalgebra i (hGc n)
  · rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (MvPowerSeries.mapAlgHom (σ := σ) i : MvPowerSeries σ K →+* MvPowerSeries σ K') F).trans
      (by rw [hGe, map_zero])

theorem mapAlgHom_mem_boundedAlgebraicSeriesAlgebra {σ : Type} (η : Desingularization.LogRegularModels.SeminormPoint k K) (η' : Desingularization.LogRegularModels.SeminormPoint k K') (i : K →ₐ[k] K')
    (hv : ∀ f, η.v f = η'.v (i f)) (hR' : η'.R = ⊤) (F : boundedAlgebraicSeriesAlgebra η σ) :
    MvPowerSeries.mapAlgHom (σ := σ) i F.1 ∈ boundedAlgebraicSeriesAlgebra η' σ := by
  have hle : boundedAlgebraicSeriesAlgebra η σ ≤ (boundedAlgebraicSeriesAlgebra η' σ).comap (MvPowerSeries.mapAlgHom (σ := σ) i) :=
    Algebra.adjoin_le fun G hG => Algebra.subset_adjoin (R := k) (mapAlgHom_mem_boundedAlgebraicSeries η η' i hv hR' hG)
  exact hle F.2

end BoundedSeriesMap
end Desingularization.SemistableReduction.CubeTranslations
