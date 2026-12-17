import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.PushedValuationChart
import Desingularization.SemistableReduction.SncBlowups.GaussExtensionRegularity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRegularAtMultiGaussExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation
universe u

section
variable {k K K' K'' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem algHom_ext_of_eq_on_base_and_var (hDeformationExtension : DeformationExtensionProperties k) {L : Type u} [CommRing L] [IsDomain L] [Algebra k L] {i : K →ₐ[k] K'} {u : K'}
    (hV : IsPureTranscendentalExtension i ![u]) (φ ψ : K' →ₐ[k] L) (h1 : ∀ f, φ (i f) = ψ (i f)) (h2 : φ u = ψ u) : φ = ψ := by
  refine hDeformationExtension.hom_ext _ φ ψ hV.2 ?_
  rintro f (⟨g, rfl⟩ | ⟨a, rfl⟩)
  · exact h1 g
  · fin_cases a; exact h2

theorem algHom_ext_of_eq_on_base_and_vars (hDeformationExtension : DeformationExtensionProperties k) {L : Type u} [CommRing L] [IsDomain L] [Algebra k L] {ι : Type} {i' : K' →ₐ[k] K''}
    {v : ι → K''} (hV : IsPureTranscendentalExtension i' v) (φ ψ : K'' →ₐ[k] L) (h1 : ∀ f, φ (i' f) = ψ (i' f)) (h2 : ∀ b, φ (v b) = ψ (v b)) :
    φ = ψ := by
  refine hDeformationExtension.hom_ext _ φ ψ hV.2 ?_
  rintro f (⟨g, rfl⟩ | ⟨b, rfl⟩)
  · exact h1 g
  · exact h2 b

noncomputable def constantCoeffAlgHom {σ : Type} (τ : SeriesAlgHom k K'' σ) : K'' →ₐ[k] K'' :=
  { (constantCoeff (σ := σ) (R := K'')).comp (τ : K'' →+* MvPowerSeries σ K'') with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

theorem constantCoeffAlgHom_apply {σ : Type} (τ : SeriesAlgHom k K'' σ) (f : K'') : constantCoeffAlgHom τ f = constantCoeff (τ f) := rfl

theorem isDeformation_of_constantCoeff_eq (hDeformationExtension : DeformationExtensionProperties k) {σ ι : Type} {i' : K' →ₐ[k] K''} {v : ι → K''} (hV : IsPureTranscendentalExtension i' v) (τ : SeriesAlgHom k K'' σ)
    (h1 : ∀ f, constantCoeff (τ (i' f)) = i' f) (h2 : ∀ b, constantCoeff (τ (v b)) = v b) : IsDeformation τ := by
  have e := algHom_ext_of_eq_on_base_and_vars hDeformationExtension hV (constantCoeffAlgHom τ) (AlgHom.id k K'')
    (fun f => by rw [constantCoeffAlgHom_apply, h1]; rfl) (fun b => by rw [constantCoeffAlgHom_apply, h2]; rfl)
  intro f
  have := DFunLike.congr_fun e f
  rwa [constantCoeffAlgHom_apply] at this

theorem isDeformation_of_extendsFixing (hDeformationExtension : DeformationExtensionProperties k) {σ ι : Type} {i' : K' →ₐ[k] K''} {v : ι → K''} (hV : IsPureTranscendentalExtension i' v)
    {τ₀ : SeriesAlgHom k K' σ} {τ : SeriesAlgHom k K'' σ} (hm : IsDeformation τ₀) (hE : ExtendsFixing i' v τ₀ τ) : IsDeformation τ := by
  refine isDeformation_of_constantCoeff_eq hDeformationExtension hV τ (fun f => ?_) (fun b => ?_)
  · rw [← coeff_zero_eq_constantCoeff_apply, hE.1 f 0, coeff_zero_eq_constantCoeff_apply, hm f]
  · rw [hE.2 b, constantCoeff_C]

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRegularAtMultiGaussExtension
