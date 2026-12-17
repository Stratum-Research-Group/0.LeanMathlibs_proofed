import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SameGeometricCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.seminorm_div_eq_untiltNorm_of_correspondsToBallPoint (hCy : UntiltFieldIsValued V) {n : ℕ} {π₀ : O} (hπ : V.v π₀ < 1)
    {h : MvPowerSeries (Fin n) (WittVector p O)} {A : Subalgebra k K'} {𝔭 : Ideal A} (h𝔭 : 𝔭.IsPrime)
    {G : K' → MvPowerSeries (Fin n) (WittVector p O)} {P Q : UntiltPoint V k K' t} {ε : Fin n → O}
    {ψ₀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ₀ : IsOpenUnitBallPoint V 0 ψ₀) (hψ : IsOpenUnitBallPoint V ε ψ) (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.CorrespondsToBallPoint π₀ h A G P ψ₀) (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.CorrespondsToBallPoint π₀ h A G Q ψ)
    (hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P (localizationAt A 𝔭)) {u b : A} (hb : b ∉ 𝔭) :
    Q.seminorm ((u : K') / b) = untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (G u)) := by
  have hs := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.sameGeometricCenter_of_correspondsToBallPoint hCy hπ h𝔭 hψ₀ hψ hP hQ hcR
  have hU := NormalizedBlowupLocalization.isUnitIn_localizationAt (p := 𝔭) hb
  have hQb := hs.2.1.2 b hU.1
  have hQ1 : Q.seminorm b = 1 := le_antisymm hQb.1 (not_lt.1 fun hlt => hQb.2.1 hlt hU)
  have hf : (u : K') / b ∈ localizationAt A 𝔭 := (IntegralClosureLocalization.mem_localizationAt_iff h𝔭).2 ⟨u, b, hb, rfl⟩
  have e : (u : K') / b * b = u := div_mul_cancel₀ _ (IntegralClosureLocalization.coe_ne_zero_of_notMem hb)
  have e2 : Q.seminorm u = Q.seminorm ((u : K') / b) := by
    calc Q.seminorm (u : K') = Q.seminorm ((u : K') / b * b) := by rw [e]
      _ = Q.seminorm ((u : K') / b) := by rw [NormalizedBlowupCenterSeminorm.seminorm_mul hCy Q (hs.2.1.1 hf) (hs.2.1.1 hU.1), hQ1, mul_one]
  rw [← e2]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.seminorm_eq_untiltNorm_of_eval_eq hCy (hQ.2.1 u.2) (hQ.2.2 u u.2 (hQ.2.1 u.2)) hQ.1
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.supNormMulOnOpenMoves_of_openMovesEqUnitBallPoints (k : Type u) [CommRing k] [IsLocalRing k] (hMB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesEqUnitBallPoints k) (hNP : ExistsPosNormOfCenter k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormMulOnOpenMoves k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBaseWellBehaved hAC hCy F₀ N? l X' hb J P R hJ hPt hR hcR hconst f hf g hg
  have hp : F₀.p = p := F₀.pe
  obtain ⟨A, 𝔭, h𝔭, rfl, n, π₀, h, G, hπ, hmul, ⟨ψ₀, hψ₀, hcP⟩, hmv, hball⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.exists_chart_correspondsToBallPoints hMB hNP hBaseWellBehaved hAC hCy X' hb hJ hPt hR hcR hconst
  have key : ∀ (u b : A), b ∉ 𝔭 → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.supNormOnOpenMoves N? X' P ((u : K') / b) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.openBallSup V π₀ h (G u) := by
    intro u b hb
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.supNormOnOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.openBallSup
    congr 1
    ext t
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rcases hQ with rfl | hmove
      · exact ⟨ψ₀, ⟨0, hψ₀⟩, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.seminorm_div_eq_untiltNorm_of_correspondsToBallPoint hCy hπ h𝔭 hψ₀ hψ₀ hcP hcP hcR hb).symm⟩
      · obtain ⟨ε, ψ, hψ, hQc⟩ := hmv Q hmove
        exact ⟨ψ, ⟨ε, hψ⟩, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.seminorm_div_eq_untiltNorm_of_correspondsToBallPoint hCy hπ h𝔭 hψ₀ hψ hcP hQc hcR hb).symm⟩
    · rintro ⟨ψ, ⟨ε, hψ⟩, rfl⟩
      obtain ⟨Q, hQB, hQc⟩ := hball ε ψ hψ
      exact ⟨Q, hQB, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.seminorm_div_eq_untiltNorm_of_correspondsToBallPoint hCy hπ h𝔭 hψ₀ hψ hcP hQc hcR hb⟩
  obtain ⟨u, b, hb, rfl⟩ := (IntegralClosureLocalization.mem_localizationAt_iff h𝔭).1 hf
  obtain ⟨u', b', hb', rfl⟩ := (IntegralClosureLocalization.mem_localizationAt_iff h𝔭).1 hg
  have hbb : b * b' ∉ 𝔭 := fun h0 => (h𝔭.mem_or_mem h0).elim hb hb'
  have e : (u : K') / b * ((u' : K') / b') = ((u * u' : A) : K') / ((b * b' : A) : K') := by
    push_cast; rw [div_mul_div_comm]
  rw [e, key _ _ hbb, key u b hb, key u' b' hb', ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.openBallSup_mul V π₀ hπ h]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.openBallSup
  congr 1
  apply Set.image_congr
  rintro ψ ⟨ε, hψ⟩
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (hmul u u.2 u' u'.2)
  have hd := OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries V (isDistinguishedSubTeichmuller V) ψ π₀ h hπ
  congr 1
  exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).2.2.2.2.2.2.1 _ _
    (Ideal.mem_span_singleton.2 ⟨ψ t, by rw [← map_mul, ← ht, map_sub]; rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint
