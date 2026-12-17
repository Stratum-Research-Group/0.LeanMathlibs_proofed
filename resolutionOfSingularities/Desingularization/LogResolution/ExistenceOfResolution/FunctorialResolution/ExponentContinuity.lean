import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentContinuity

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exponent_continuity_of_models {p : ℕ} [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModel.{u} p) (hPs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentFunctionRealizedByModel.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LogRatioExtendsToCompactSpace.{u} p := by
  intro Tr hTr E n hn hr
  obtain ⟨L, tL, cL, ev, hon, hcont⟩ := hB E
  refine ⟨L, tL, cL, ev, hon, fun M hM => ?_⟩
  obtain ⟨W, ρ, K, hρ, hlift⟩ := hPs Tr hTr E n hn hr M hM
  obtain ⟨Λ, hΛc, hΛ⟩ := hcont W ρ hρ K M hM
  refine ⟨Λ, hΛc, fun P hPg => ?_⟩
  obtain ⟨χ', j', hc, hi, heq⟩ := hlift P hPg
  rw [hΛ P hPg χ' j' hc hi, heq]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentContinuity
