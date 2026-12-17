import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.TangentModelTriangularAutomorphism
import Desingularization.LogResolution.AdditivePolynomials.TangentModelTranslation
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

theorem tangentModelsDifferByTriangularAut {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystems.FiberSystemHomogeneous k) : TangentModelsDifferByTriangularAut k p := by
  intro K P _ _ _ _ _ v G η hV _ _ hsm n t j hj hP ht
  refine ⟨?_, ?_⟩
  · intro S S' hM
    exact PolydiscAutomorphismCriterion.exists_isPolydiscAutomorphism_of_model_eq hVC hFH η hsm t j hj hP ht S S' hM
  · intro S a ha
    exact PolydiscAutomorphismCriterion.exists_tangentModelData_comp_translate hVC hFV hFH η hsm t j hj hP ht S a ha

end Desingularization.LogResolution.AnalyticFrames
