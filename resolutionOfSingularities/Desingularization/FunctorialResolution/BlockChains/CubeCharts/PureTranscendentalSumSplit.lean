import Desingularization.SemistableReduction.CubeCharts.PureTranscendentalSumSplit
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.FiniteLocalizationOfAdjoin
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K K' Kc : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {ι ι' : Type}

end

section
variable {k : Type u} [Field k] {ι Γ : Type} (γ : Γ)

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isPureTranscendentalExtension_and_isGaussExtension_of_ne (hGE : GaussExtensionProperties k) {A₀ Ac A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι Γ : Type} [Fintype ι] [Fintype Γ] {ic : A₀.K →ₐ[k] Ac.K}
    {μ : ι → Ac.K} (hcc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ (fun _ => 1)) {i₁ : A₀.K →ₐ[k] A₁.K} {v : Γ × ι → A₁.K}
    (hc1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1)) (γ : Γ) (κ : Ac.K →ₐ[k] A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = v (γ, b)) {c : Γ × ι → ℝ} (hpos : ∀ a, 0 < c a) {η : A₀.Point} {ζ : Ac.Point} {η₁ : A₁.Point}
    (hζ : IsGaussExtension ic μ (fun b => c (γ, b)) η ζ) (h1 : IsGaussExtension i₁ v c η η₁) :
    IsPureTranscendentalExtension κ (fun a : {x : Γ × ι // ¬ x.1 = γ} => v a.1) ∧
      IsGaussExtension κ (fun a : {x : Γ × ι // ¬ x.1 = γ} => v a.1) (fun a => c a.1) ζ η₁ := by
  have hV1 : IsPureTranscendentalExtension i₁ v := ⟨hc1.indep, hc1.gen⟩
  have hall : IsPureTranscendentalExtension i₁ (Sum.elim (fun a : {x : Γ × ι // ¬ x.1 = γ} => v a.1) (fun b => v (γ, b))) := by
    have := isPureTranscendentalExtension_comp_equiv i₁ v ((Equiv.sumComm _ _).trans (sumEquivProdSplit γ)) hV1
    convert this using 1
    funext x; cases x <;> rfl
  have hw := isPureTranscendentalExtension_of_sum_elim ic μ i₁ κ (fun b => v (γ, b)) _ ⟨hcc.indep, hcc.gen⟩ hκ1 hκ2 hall
  exact ⟨hw, isGaussExtension_of_sumEquiv hGE (sumEquivProdSplit γ) ic μ i₁ κ v c η ζ η₁ ⟨hcc.indep, hcc.gen⟩ hκ1 hκ2 hw hpos hζ h1⟩
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
