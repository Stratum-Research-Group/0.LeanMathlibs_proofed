import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussTupleEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

namespace MapBoundedAlgebraicSeries
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mapAlgHom_injective {σ : Type} (i : K →ₐ[k] K') :
    Function.Injective (MvPowerSeries.mapAlgHom (σ := σ) i) := by
  intro F G h
  ext d
  apply i.injective
  have hd := congrArg (coeff d) h
  simpa [mapAlgHom_apply, coeff_map] using hd

theorem mapAlgHom_mem_polynomialSubalgebra {σ : Type} (i : K →ₐ[k] K') {F : MvPowerSeries σ K} (hF : F ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) :
    MvPowerSeries.mapAlgHom (σ := σ) i F ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K') σ := by
  unfold polynomialSubalgebra at hF ⊢
  have h1 : MvPowerSeries.mapAlgHom (σ := σ) i F ∈
      (Algebra.adjoin vk.integer ((fun f => (C f : MvPowerSeries σ K)) '' ((⊤ : Subalgebra vk.integer K) : Set K) ∪ Set.range X)).map
        ((MvPowerSeries.mapAlgHom (σ := σ) i).restrictScalars vk.integer) := ⟨F, hF, rfl⟩
  rw [← Algebra.adjoin_image] at h1
  refine Algebra.adjoin_mono ?_ h1
  rintro z ⟨y, hy | ⟨j, rfl⟩, rfl⟩
  · obtain ⟨f, -, rfl⟩ := hy
    left
    exact ⟨i f, Algebra.mem_top, by simp [mapAlgHom_apply, map_C]⟩
  · right
    exact ⟨j, by simp [mapAlgHom_apply, map_X]⟩

theorem mapAlgHom_mem_boundedAlgebraicSeries {σ : Type} (η : SeminormPoint vk K) (η' : SeminormPoint vk K') (i : K →ₐ[k] K')
    (hv : ∀ f, η.v f = η'.v (i f)) (hR' : η'.R = ⊤) {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) :
    MvPowerSeries.mapAlgHom (σ := σ) i F ∈ boundedAlgebraicSeries η' σ := by
  obtain ⟨⟨t, -, ht⟩, G, hG0, hGc, hGe⟩ := hF
  refine ⟨⟨t, fun d => by rw [hR']; exact Algebra.mem_top, fun d => ?_⟩,
    G.map (MvPowerSeries.mapAlgHom (σ := σ) i : MvPowerSeries σ K →+* MvPowerSeries σ K'), ?_, ?_, ?_⟩
  · have h2 := ht d
    rw [hv] at h2
    simpa [mapAlgHom_apply, coeff_map] using h2
  · exact (Polynomial.map_ne_zero_iff (mapAlgHom_injective i)).mpr hG0
  · intro n
    rw [Polynomial.coeff_map]
    exact mapAlgHom_mem_polynomialSubalgebra i (hGc n)
  · rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (MvPowerSeries.mapAlgHom (σ := σ) i : MvPowerSeries σ K →+* MvPowerSeries σ K') F).trans
      (by rw [hGe, map_zero])

theorem mapAlgHom_mem_boundedAlgebraicSeriesAlgebra {σ : Type} (η : SeminormPoint vk K) (η' : SeminormPoint vk K') (i : K →ₐ[k] K')
    (hv : ∀ f, η.v f = η'.v (i f)) (hR' : η'.R = ⊤) (F : boundedAlgebraicSeriesAlgebra η σ) :
    MvPowerSeries.mapAlgHom (σ := σ) i F.1 ∈ boundedAlgebraicSeriesAlgebra η' σ := by
  have hle : boundedAlgebraicSeriesAlgebra η σ ≤ (boundedAlgebraicSeriesAlgebra η' σ).comap (MvPowerSeries.mapAlgHom (σ := σ) i) :=
    Algebra.adjoin_le fun G hG => Algebra.subset_adjoin (R := k) (mapAlgHom_mem_boundedAlgebraicSeries η η' i hv hR' hG)
  exact hle F.2

end MapBoundedAlgebraicSeries
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
