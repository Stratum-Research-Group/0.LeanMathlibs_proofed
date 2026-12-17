import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TrivialPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
universe u

section
variable {k K K' K'' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem algHom_ext_of_isPurelyTranscendentalBy_single (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {L : Type u} [CommRing L] [IsDomain L] [Algebra k L] {i : K →ₐ[k] K'} {u : K'}
    (hV : IsPurelyTranscendentalBy i ![u]) (φ ψ : K' →ₐ[k] L) (h1 : ∀ f, φ (i f) = ψ (i f)) (h2 : φ u = ψ u) : φ = ψ := by
  refine hPowerSeriesExtensionProperties.hom_ext _ φ ψ hV.2 ?_
  rintro f (⟨g, rfl⟩ | ⟨a, rfl⟩)
  · exact h1 g
  · fin_cases a
    exact h2

theorem algHom_ext_of_isPurelyTranscendentalBy (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {L : Type u} [CommRing L] [IsDomain L] [Algebra k L] {ι : Type} {i' : K' →ₐ[k] K''}
    {v : ι → K''} (hV : IsPurelyTranscendentalBy i' v) (φ ψ : K'' →ₐ[k] L) (h1 : ∀ f, φ (i' f) = ψ (i' f)) (h2 : ∀ b, φ (v b) = ψ (v b)) :
    φ = ψ := by
  refine hPowerSeriesExtensionProperties.hom_ext _ φ ψ hV.2 ?_
  rintro f (⟨g, rfl⟩ | ⟨b, rfl⟩)
  · exact h1 g
  · exact h2 b

noncomputable def constantCoeffAlgHom {σ : Type} (τ : PowerSeriesHom vk K'' σ) : K'' →ₐ[k] K'' :=
  { (constantCoeff (σ := σ) (R := K'')).comp (τ : K'' →+* MvPowerSeries σ K'') with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

theorem constantCoeffAlgHom_apply {σ : Type} (τ : PowerSeriesHom vk K'' σ) (f : K'') : constantCoeffAlgHom τ f = constantCoeff (τ f) := rfl

theorem isDeformationMap_of_constantCoeff_eq (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {σ ι : Type} {i' : K' →ₐ[k] K''} {v : ι → K''} (hV : IsPurelyTranscendentalBy i' v) (τ : PowerSeriesHom vk K'' σ)
    (h1 : ∀ f, constantCoeff (τ (i' f)) = i' f) (h2 : ∀ b, constantCoeff (τ (v b)) = v b) : IsDeformationMap τ := by
  have e := algHom_ext_of_isPurelyTranscendentalBy hPowerSeriesExtensionProperties hV (constantCoeffAlgHom τ) (AlgHom.id k K'')
    (fun f => by rw [constantCoeffAlgHom_apply, h1]; rfl) (fun b => by rw [constantCoeffAlgHom_apply, h2]; rfl)
  intro f
  have := DFunLike.congr_fun e f
  rwa [constantCoeffAlgHom_apply] at this

theorem isDeformationMap_of_isExtensionFixing (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {σ ι : Type} {i' : K' →ₐ[k] K''} {v : ι → K''} (hV : IsPurelyTranscendentalBy i' v)
    {τ₀ : PowerSeriesHom vk K' σ} {τ : PowerSeriesHom vk K'' σ} (hm : IsDeformationMap τ₀) (hE : IsExtensionFixing i' v τ₀ τ) : IsDeformationMap τ := by
  refine isDeformationMap_of_constantCoeff_eq hPowerSeriesExtensionProperties hV τ (fun f => ?_) (fun b => ?_)
  · rw [← coeff_zero_eq_constantCoeff_apply, hE.1 f 0, coeff_zero_eq_constantCoeff_apply, hm f]
  · rw [hE.2 b, constantCoeff_C]

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension
