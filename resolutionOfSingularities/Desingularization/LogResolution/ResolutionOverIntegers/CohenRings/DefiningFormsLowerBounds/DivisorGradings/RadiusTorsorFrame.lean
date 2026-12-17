import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.IdealNormExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {m : ℕ} {t : Fin m → k}

theorem exists_isRadiusTorsorFrame (hI : IdealSheafProperties k) (hM : ModelProperties k) (hV : VarietyProperties k) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t) (hb : ChartAxioms k)
    (hnf : NormalizationFinite k) (htt : RadiusTorsorRestrictMemSpecOfMemChart k) {j : ℕ}
    (F : EquivariantBoundaryVariety k K j) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) (hP : ∀ R ∈ F.X, IsPrincipalAt F.π R) {r : ℕ} (hr : 0 < r) :
    ∃ F' : EquivariantBoundaryVariety k (RatFunc K) (j + 1), IsRadiusTorsorFrame F F.X F.π unitIdeal r (RatFunc.X : RatFunc K) F' ∧
      Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F F.X F.π unitIdeal ∧
      (∀ w' : LocalSeminorm k (RatFunc K), w' ∈ F'.tube F'.X ↔ w'.R ∈ F'.X ∧ ∃ w : LocalSeminorm k K, w'.RestrictsTo w ∧ w ∈ F.tube F.X ∧
        w'.v RatFunc.X ^ r * idealNorm F.X unitIdeal w = idealNorm F.X F.π w) ∧
      ∀ R' ∈ F'.X, IsLocalSubalgebra R' ∧ comapBase R' ∈ F.X := by
  have h := radiusTorsorHypotheses_of_isPrincipalAt hI hV F hP
  obtain ⟨F', hX, hπ, hp, hg, hT, hu, htube, -⟩ := hR K j F hsc F.X F.X F.π unitIdeal r (hM.self F).1
    (isOpenSubspace_self hV F.var) ⟨⊤, hV.top F.var⟩ F.inv hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    (RatFunc K) RatFunc.X RatFunc.transcendental_X RatFunc.adjoin_X
  have hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π unitIdeal r := ⟨(hM.self F).1, isOpenSubspace_self hV F.var, ⟨⊤, hV.top F.var⟩, F.inv, hr,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have htr : ∀ R' ∈ radiusTorsorOfIdeals F.G F.X F.π unitIdeal r (RatFunc.X : RatFunc K), IsLocalSubalgebra R' ∧ comapBase R' ∈ F.X := by
    intro R' hR'
    obtain ⟨hloc, -, hdown⟩ := RadiusTorsor.isLocalSubalgebra_and_normal_of_mem_radiusTorsorOfIdeals hb hnf htt hH RatFunc.transcendental_X RatFunc.adjoin_X R' hR'
    obtain ⟨A, m₁, m₂, hD, hRA⟩ := id hR'
    exact ⟨hloc, hD.2.2.1 (hdown A m₁ m₂ hD hRA)⟩
  refine ⟨F', ⟨RatFunc.transcendental_X, RatFunc.adjoin_X, hX, hπ, hp, hg, hT,
    fun A m₁ m₂ hd => (hu A m₁ m₂ hd).1⟩, h, htube, fun R' hR' => htr R' (hX ▸ hR')⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm
