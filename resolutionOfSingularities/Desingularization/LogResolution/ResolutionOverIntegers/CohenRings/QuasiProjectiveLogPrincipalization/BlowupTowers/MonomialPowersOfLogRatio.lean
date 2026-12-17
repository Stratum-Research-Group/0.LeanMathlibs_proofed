import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogStepPreservation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.InvariantChartUnion
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalBoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltPointsLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorCongr
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.CountableTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BaseRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealsOnTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PrincipalBoundaryGerm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.InvariantChartUnion.pow_le_exp_mul_pow_iff_log_div_sub_le {a b y : ℝ} {m n : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    a ^ n ≤ Real.exp ((m : ℝ) * n * y) * b ^ m ↔ Real.log a / m - Real.log b / n ≤ y := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_pow, div_sub_div _ _ hm'.ne' hn'.ne', div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end InvariantChartUnion

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsMonomialPowersOfLogRatio_of_stablePullback (hFN : FiniteNormalization k) (hStablePullback : BaseBoundaryVariety.StablePullbackToRadiusTorsor k p κ red sb tb φ) : LogStepPreservation.ExistsMonomialPowersOfLogRatio k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hAx hGV hOK i r₀ D ψn ψd Dn Dd hn hd hDn hDd W hWmo hinv _hsnc hprin
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  have := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K) : FaithfulSMul k (T.Kf i))
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower.faithfulSMul_of_isScalarTower (K := T.Kf i) D.K₂
  have := hasBoundaryVariety_of_frobeniusLiftBase hBR
  have hCy : UntiltFieldIsValued V := hGV.2.2.1
  have hπ := TowerLeafDescent.isPrincipalAt_boundaryIdeal (ModelAxioms.chartAxioms k) (T.X' i)
  have hr : 0 < r₀ := PullToExtensionStability.radius_pos_of_isRadiusTorsorVariable D.rad
  rcases W.eq_empty_or_nonempty with he | hne
  · subst he
    refine ⟨unitIdeal, unitIdeal, ⟨RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isCoherentIdeal_empty _, RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isHomogeneousIdeal_empty _ _,
      fun R hR => absurd hR (Set.notMem_empty R)⟩,
      ⟨RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isCoherentIdeal_empty _, RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isHomogeneousIdeal_empty _ _, fun R hR => absurd hR (Set.notMem_empty R)⟩, ?_⟩
    rintro w w₂ P - - - ⟨R, hR, -⟩
    exact absurd hR (Set.notMem_empty R)
  obtain ⟨Wm, hWm, hWo⟩ := hWmo
  obtain ⟨hWv, hov⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hWm hWo hne
  have hX := D.X2.F.var
  have hWW := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isOpenSubspace_self (ModelAxioms.varietyProperties k) hWv
  have hY : ∀ ψ, IsStableOnCube V tb B T i ψ → D.X2.F.IsAdmissibleIdeal W (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ)) := fun ψ hψ =>
    InvariantChartUnion.isAdmissibleIdeal_pullback_of_liesOver hWv hov (hStablePullback hBR K O V B T hAx hGV hOK i r₀ D ψ hψ).1
  have hIM : ∀ ψ, IsStableOnCube V tb B T i ψ → (∀ R ∈ W, IsPrincipalAt (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ)) R) → ∀ e : ℕ,
      IsInvertibleMonomialIdeal D.X2.F W (idealPow (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ)) e) := by
    intro ψ hψ hP e
    have hq := hY ψ hψ
    refine ⟨((ModelAxioms.idealSheafProperties k).ops hq.1 hq.1).2.2.1 e, ((ModelAxioms.idealSheafProperties k).ops_inv hq.1 hq.2.1 hq.2.1).2.2.1 e, fun R hR => ?_⟩
    obtain ⟨g, hg⟩ := hP R hR
    obtain ⟨hsub, -, T0, -, ⟨f, hfT, hf0⟩, hT0⟩ := (ModelAxioms.idealSheafProperties k).at_pt hWW hq.1 hR
    have hgJ : g ∈ pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ) R := by
      rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
    have hgR : g ∈ R := hsub hgJ
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hfJ : f ∈ pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ) R := by
        rw [hT0]; exact Submodule.subset_span hfT
      rw [hg] at hfJ
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hfJ
      exact hf0 (by rw [← ha, smul_zero])
    have hcos := hq.2.2 R hR
    have hm : g ∈ boundaryMonoid (pullback D.X2.F.X D.X2.F.π) R := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal.mem_boundaryMonoid_of_eq_spanIn_singleton hgR hg0 hg hcos
    have hπR : pullback D.X2.F.X D.X2.F.π R ⊆ R := fun x hx => (hcos hx).1
    refine ⟨g ^ e, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal.pow_mem_boundaryMonoid hπR hm e, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupMonomiality.idealPow_spanIn hg e, Set.singleton_pow]
  have hnorm : ∀ ψ, IsStableOnCube V tb B T i ψ → ∀ (w : LocalSeminorm k (T.Kf i)) (w₂ : LocalSeminorm k D.K₂) (P : UntiltPoint V k D.K₂ tb),
      w₂ ∈ D.X2.F.normSphere → w₂.RestrictsTo w → P.LiesOver w₂ → (∃ R ∈ W, w₂.IsCentredAt R) → ∀ e : ℕ,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (idealPow (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ)) e) P = idealNorm (T.X' i).F.X ψ w ^ e ∧
        0 < idealNorm (T.X' i).F.X ψ w := by
    intro ψ hψ w w₂ P hL hres hPo ⟨R, hR, hcR⟩ e
    have hq := hY ψ hψ
    have hUp := hStablePullback hBR K O V B T hAx hGV hOK i r₀ D ψ hψ
    obtain ⟨R0, hR0, hd⟩ := hov R hR
    have hc0 : w₂.IsCentredAt R0 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hcR hd
    have hPw : (MonomialNormOnUnitBall.restrict (K := T.Kf i) P).LiesOver w := by
      refine ⟨?_, fun f => ?_⟩
      · show w.R = comapBase (K := T.Kf i) P.R
        rw [hres.1, hPo.1]
      · rw [hres.2 f, hPo.2, MonomialNormOnUnitBall.restrict_seminorm]
    have e1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (idealPow (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ)) e) P = idealNorm D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ) w₂ ^ e := by
      rw [TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hPo, ((ModelAxioms.pointProperties k).norm_ops hWv hq.1 hq.1 ⟨R, hR, hcR⟩).2.2.1 e,
        (ModelAxioms.pointProperties k).norm_pull hX hWv hov hUp.1.1 ⟨R, hR, hcR⟩]
    have e2 : idealNorm D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ) w₂ = idealNorm (T.X' i).F.X ψ w := by
      rw [← TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hPo, ← TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hPw]
      exact PullToExtensionStability.untiltIdealNorm_pullToExtension_eq_restrict hCy D.rad hr hπ hψ.1 P ⟨R0, hR0, (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hPo R0).2 hc0⟩
    refine ⟨by rw [e1, e2], ?_⟩
    have hPt : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tb) D.X2.F D.X2.F.X := by
      obtain ⟨⟨h1, h2, R1, hR1, hc1⟩, hL2⟩ := hL
      refine ⟨by rw [← hPo.1]; exact h1, by rw [← hPo.1]; exact h2, ⟨R1, hR1, (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hPo R1).2 hc1⟩, ?_⟩
      rw [TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hPo, hL2]; exact Real.exp_lt_one_iff.2 (by norm_num)
    obtain ⟨h1, h2, ⟨R1, hR1, hc1⟩, -⟩ := PullToExtensionStability.restrict_mem_untiltTube hCy D.rad hr hπ P hPt
    have htw : w ∈ (T.X' i).F.tube (T.X' i).F.X :=
      ⟨by rw [hPw.1]; exact h1, by rw [hPw.1]; exact h2, R1, hR1, (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hPw R1).1 hc1⟩
    exact (ModelAxioms.modelProperties k).pos ((ModelAxioms.modelProperties k).self _).1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isOpenSubspace_self (ModelAxioms.varietyProperties k) (T.X' i).F.var) hψ.1
      hψ.2.2.1 htw
  refine ⟨_, _, hIM ψn hn (fun R hR => (hprin R hR).1) Dd, hIM ψd hd (fun R hR => (hprin R hR).2) Dn, ?_⟩
  intro w w₂ P hL hres hPo hc y
  obtain ⟨ea, ha⟩ := hnorm ψn hn w w₂ P hL hres hPo hc Dd
  obtain ⟨eb, hb⟩ := hnorm ψd hd w w₂ P hL hres hPo hc Dn
  rw [ea, eb]
  unfold logRatioNorm
  exact InvariantChartUnion.pow_le_exp_mul_pow_iff_log_div_sub_le ha hb hDn hDd
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
