import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogStepPreservation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RegularLogResolutionOfTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorIntegrality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace InvariantChartUnion
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.InvariantChartUnion.invariantChartUnion {j : ℕ} (G : TorusGrading Λ K j) (W : PointSpace Λ K) : PointSpace Λ K :=
  {R | R ∈ W ∧ ∃ A : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ W}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.InvariantChartUnion.isCoveredByHomogeneousCharts_invariantChartUnion {j : ℕ} (G : TorusGrading Λ K j) (W : PointSpace Λ K) : G.IsCoveredByHomogeneousCharts (invariantChartUnion G W) := by
  rintro R ⟨-, A, hA, hAi, hRA, hAW⟩
  exact ⟨A, hA, hAi, hRA, fun R' hR' => ⟨hAW hR', A, hA, hAi, hR', hAW⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.InvariantChartUnion.isOpenSubspace_invariantChartUnion_self {j : ℕ} (G : TorusGrading Λ K j) (W : PointSpace Λ K) : IsOpenSubspace (invariantChartUnion G W) (invariantChartUnion G W) := by
  refine ⟨le_rfl, ?_⟩
  rintro R ⟨-, A, hA, hAi, hRA, hAW⟩
  exact ⟨A, hA, hRA, fun R' hR' => ⟨hAW hR', A, hA, hAi, hR', hAW⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.InvariantChartUnion.isHomogeneousIdeal_of_invariantChartUnion {j : ℕ} {G : TorusGrading Λ K j} {W : PointSpace Λ K} {J : IdealSheaf Λ K}
    (h : G.IsHomogeneousIdeal (invariantChartUnion G W) J) : G.IsHomogeneousIdeal W J := by
  intro A hA hAi hAW
  exact h A hA hAi (fun R hR => ⟨hAW hR, A, hA, hAi, hR, hAW⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.InvariantChartUnion.pullback_congr {W : PointSpace Λ K} {Y Y' : IdealSheaf Λ K} (h : ∀ R ∈ W, Y R = Y' R) (S : Subalgebra Λ K) :
    pullback W Y S = pullback W Y' S := by
  unfold pullback; congr 1; ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

end

section
variable {k : Type u} [CommRing k] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogGeometryFoundations k]
variable {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.InvariantChartUnion.isAdmissibleIdeal_pullback_of_liesOver {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} {J : IdealSheaf k K}
    (hWv : IsNormalVariety W) (hov : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W F.X) (hJ : F.IsAdmissibleIdeal F.X J) : F.IsAdmissibleIdeal W (pullback F.X J) := by
  have hX := F.var
  have hp := (ModelAxioms.idealSheafProperties k).pull_idl hX (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isOpenSubspace_self (ModelAxioms.varietyProperties k) hWv) hov hJ.1
  have hpi := (ModelAxioms.idealSheafProperties k).pull_idl hX (isOpenSubspace_invariantChartUnion_self F.G W) (fun R hR => hov R hR.1) hJ.1
  refine ⟨hp.1, isHomogeneousIdeal_of_invariantChartUnion (hpi.2.2 F.G F.inv (isCoveredByHomogeneousCharts_invariantChartUnion F.G W) hJ.2.1), fun R hR => ?_⟩
  have h := hp.2.1 (pullback F.X F.π) hJ.2.2 R hR
  obtain ⟨R₀, hR₀, hd⟩ := hov R hR
  rwa [(ModelAxioms.idealSheafProperties k).pull_pull hX hX (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_self _) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination.isLocalSubalgebra_of_mem (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) hWv hR)
    ⟨R₀, hR₀, hd⟩] at h
end
end InvariantChartUnion

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.stablePullbackToOpenOfModel_of_radiusTorsor (hFN : FiniteNormalization k) (hStablePullback : BaseBoundaryVariety.StablePullbackToRadiusTorsor k p κ red sb tb φ) (hPU0 : TorusFrameHypotheses.PullToExtensionIsAdmissible k) : LogStepPreservation.StablePullbackToOpenOfModel k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hAx hGV hOK i r₀ D J hJ W ⟨Wm, hWm, hWo⟩ heqv
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  have := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K) : FaithfulSMul k (T.Kf i))
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower.faithfulSMul_of_isScalarTower (K := T.Kf i) D.K₂
  have := hasBoundaryVariety_of_frobeniusLiftBase hBR
  have hCy : UntiltFieldIsValued V := hGV.2.2.1
  have hUp := hStablePullback hBR K O V B T hAx hGV hOK i r₀ D J hJ
  have hπ := TowerLeafDescent.isPrincipalAt_boundaryIdeal (ModelAxioms.chartAxioms k) (T.X' i)
  have hr : 0 < r₀ := PullToExtensionStability.radius_pos_of_isRadiusTorsorVariable D.rad
  have hJq : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J := DescentDomains.idealCondition_of_stableOnTower hJ
  rcases W.eq_empty_or_nonempty with he | hne
  · subst he
    exact ⟨RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isCoherentIdeal_empty _, RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isHomogeneousIdeal_empty _ _, fun R hR => absurd hR (Set.notMem_empty R), fun P hP => by
      obtain ⟨-, -, ⟨R, hR, -⟩, -⟩ := hP; exact absurd hR (Set.notMem_empty R)⟩
  obtain ⟨hWv, hov⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hWm hWo hne
  have hX := D.X2.F.var
  have hPU := (hPU0 (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ J D.rad hπ hr hJq).2
  have hWX : ∀ R ∈ W, pullback W (RadiusTorsorTower.pullToTorsor D J) R = pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D J) R := by
    intro R hR
    have hloc : ∀ S ∈ W, IsLocalSubalgebra S := fun S hS => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hWo hS
    show pullback W (pullToExtension (T.X' i).F.X J) R = pullback D.X2.F.X (pullToExtension (T.X' i).F.X J) R
    rw [InvariantChartUnion.pullback_congr (fun S hS => (hPU S (hloc S hS) (hov S hS)).symm) R]
    exact (ModelAxioms.idealSheafProperties k).pull_pull hX hWv hov (hloc R hR) ⟨R, hR, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_refl R⟩
  have hq : D.X2.F.IsAdmissibleIdeal W (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D J)) := InvariantChartUnion.isAdmissibleIdeal_pullback_of_liesOver hWv hov hUp.1
  have hq' := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isAdmissibleIdeal_congr hq (fun R hR => (hWX R hR).symm)
  refine ⟨hq'.1, hq'.2.1, hq'.2.2, fun P hP Q hm => ?_⟩
  obtain ⟨R, hR, hPQ, -⟩ := heqv.2 P hP Q hm
  have hlev : ∀ (Q' : UntiltPoint V k D.K₂ tb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (pullback W (RadiusTorsorTower.pullToTorsor D J)) Q' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X (RadiusTorsorTower.pullToTorsor D J) Q' := by
    intro Q' hc
    obtain ⟨R₀, hR₀, hd⟩ := hov R hR
    obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb D.K₂ p O V hCy Q'
    have hc0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R₀ := (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R₀).2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R).1 hc) hd)
    rw [TorusFrameHypotheses.untiltIdealNorm_congr hWX Q', TorusFrameHypotheses.untiltIdealNorm_pullback_eq_of_isCenter V (ModelAxioms.pointProperties k) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb) hCy hX hWv hX hov (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_self _)
      hUp.1.1 hR hc hR₀ hc0]
    exact TorusFrameHypotheses.untiltIdealNorm_congr (fun S hS => (ModelAxioms.idealSheafProperties k).pull_self hX hUp.1.1 hS) Q'
  obtain ⟨R₀, hR₀, hd⟩ := hov R hR
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb D.K₂ p O V hCy P
  have hP0 : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tb) D.X2.F D.X2.F.X := ⟨hP.1, hP.2.1,
    ⟨R₀, hR₀, (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R₀).2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R).1 hPQ.1) hd)⟩, hP.2.2.2⟩
  rw [hlev Q hPQ.2.1, hlev P hPQ.1]
  exact hUp.2.2.2.2 P hP0 Q hm
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
