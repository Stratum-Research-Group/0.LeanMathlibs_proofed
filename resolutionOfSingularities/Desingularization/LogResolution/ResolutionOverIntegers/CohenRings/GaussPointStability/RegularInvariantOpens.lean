import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.SideLeafGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GeometricInputs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SliceFromGeometricInputs
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem regularInvariantOpens_of_geometricInputs [IsLocalRing k] [FaithfulSMul k K] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry.GeometricInputs k t) (hk : FrobeniusLiftBase k p κ red s t φ) (hV : IsGoodPerfectValuation k p κ t V B)
    (hB : IsAdmissibleBase k p t B) : ExistsEquivariantLeaf V t B T := by
  intro i s₀ J hJ
  haveI := DescentUnitLocus.faithfulSMul_field T i
  have C : LogBlowupEquivariance.EquivarianceFromGeometry.FrameOverBaseHypotheses V red s t φ B.F B.N (T.X' i) :=
    ⟨hk, hV.1, hV.2.2.1, hV.2.2.2.1.2, hB.1, hB.2.1, ⟨B.N_pos, B.snc⟩, hV.2.2.2.2 i (T.Kf i) (T.X' i)⟩
  rcases LogBlowupEquivariance.EquivarianceFromGeometry.exists_isRegularInvariantOpenOfModel_of_isStable H C (s := s₀.1) ⟨⟨s₀.2.1, s₀.2.2.1, s₀.2.2.2.1⟩, s₀.2⟩ hJ with
    h0 | ⟨s', L, hs', hL, hEq, hc, hp, hsp, hPS, hPV⟩
  · exact Or.inl fun w hw => h0 w.1 w.2 hw
  · refine Or.inr ⟨⟨s', hs'.2⟩, L, hL, hEq, fun w hw => hc w.1 w.2 hw, fun w h1 h2 => hp w.1 w.2 h1 h2,
      hsp, fun w hwt J' hJ' hv => hPS w.1 w.2 hwt J' hJ' hv,
      fun w R hR c J' hJ' hpr => hPV w.1 w.2 R hR c J' hJ' hpr⟩
end

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

theorem regularInvariantOpensForAllBases_of_geometricInputs (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry.GeometricInputs k t) : ExistsEquivariantLeafForAllBases k p κ red s t φ := by
  intro hk K _ _ _ O _ _ _ V B T _ hV hB
  exact regularInvariantOpens_of_geometricInputs H hk hV hB

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SliceFromGeometricInputs
