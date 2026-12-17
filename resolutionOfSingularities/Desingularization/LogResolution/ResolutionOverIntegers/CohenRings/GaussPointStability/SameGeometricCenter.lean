import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAndNormalization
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.sameGeometricCenter_of_correspondsToBallPoint (hCy : UntiltFieldIsValued V) {n : ℕ} {π₀ : O} (hπ : V.v π₀ < 1)
    {h : MvPowerSeries (Fin n) (WittVector p O)} {A : Subalgebra k K'} {𝔭 : Ideal A} (h𝔭 : 𝔭.IsPrime)
    {G : K' → MvPowerSeries (Fin n) (WittVector p O)} {P Q : UntiltPoint V k K' t} {ε : Fin n → O}
    {ψ₀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ₀ : IsOpenUnitBallPoint V 0 ψ₀) (hψ : IsOpenUnitBallPoint V ε ψ) (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.CorrespondsToBallPoint π₀ h A G P ψ₀) (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.CorrespondsToBallPoint π₀ h A G Q ψ)
    (hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P (localizationAt A 𝔭)) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P Q (localizationAt A 𝔭) := by
  have hAR : A ≤ localizationAt A 𝔭 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have vQ : ∀ x (hx : x ∈ A), Q.seminorm x = untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (G x)) := fun x hx =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.seminorm_eq_untiltNorm_of_eval_eq hCy (hQ.2.1 hx) (hQ.2.2 x hx (hQ.2.1 hx)) hQ.1
  have vP : ∀ x (hx : x ∈ A), P.seminorm x = untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (ψ₀ (G x)) := fun x hx =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.seminorm_eq_untiltNorm_of_eval_eq hCy (hP.2.1 hx) (hP.2.2 x hx (hP.2.1 hx)) hP.1
  have hd := OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries V (isDistinguishedSubTeichmuller V) ψ π₀ h hπ
  have vQ1 : ∀ x (hx : x ∈ A), Q.seminorm x ≤ 1 := fun x hx => by
    rw [vQ x hx]; exact_mod_cast (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).2.2.2.2.2.1 _
  have res : ∀ x (hx : x ∈ A), Q.seminorm x < 1 ↔ P.seminorm x < 1 := fun x hx => by
    rw [vQ x hx, vP x hx]; exact_mod_cast Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.untiltNorm_apply_lt_one_iff_of_isOpenUnitBallPoint V hπ hψ hψ₀ (G x)
  have hb1 : ∀ b : A, b ∉ 𝔭 → P.seminorm b = 1 ∧ Q.seminorm b = 1 ∧ IsUnitIn Q.R b := by
    intro b hb
    have hU := NormalizedBlowupLocalization.isUnitIn_localizationAt (p := 𝔭) hb
    have hPb := hcR.2 b hU.1
    have hP1 : P.seminorm b = 1 := le_antisymm hPb.1 (not_lt.1 fun hlt => hPb.2.1 hlt hU)
    have hQ1 : Q.seminorm b = 1 := le_antisymm (vQ1 b b.2) (not_lt.1 fun hlt => by
      have := (res b b.2).1 hlt; rw [hP1] at this; exact lt_irrefl _ this)
    refine ⟨hP1, hQ1, ?_⟩
    by_contra hn
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.eval_ne_zero_of_seminorm_pos hCy (hQ.2.1 b.2) (by rw [hQ1]; exact one_pos) ((Q.ker ⟨b, hQ.2.1 b.2⟩).2 hn)
  have hfrac := fun f (hf : f ∈ localizationAt A 𝔭) => (IntegralClosureLocalization.mem_localizationAt_iff h𝔭).1 hf
  have hRQ : localizationAt A 𝔭 ≤ Q.R := by
    intro f hf
    obtain ⟨u, b, hb, rfl⟩ := hfrac f hf
    rw [div_eq_mul_inv]; exact mul_mem (hQ.2.1 u.2) (hb1 b hb).2.2.2.2
  have hvf : ∀ (R' : UntiltPoint V k K' t) (u b : A) (f : K'), f * b = u → f ∈ R'.R → (b : K') ∈ R'.R → R'.seminorm b = 1 →
      R'.seminorm u = R'.seminorm f := by
    intro R' u b f e hf hb h1
    rw [← e, NormalizedBlowupCenterSeminorm.seminorm_mul hCy R' hf hb, h1, mul_one]
  refine ⟨hcR, ⟨hRQ, fun f hf => ?_⟩, ?_⟩
  · obtain ⟨u, b, hb, rfl⟩ := hfrac f hf
    obtain ⟨hP1, hQ1, -⟩ := hb1 b hb
    have hb0 : (b : K') ≠ 0 := IntegralClosureLocalization.coe_ne_zero_of_notMem hb
    have e : (u : K') / b * b = u := div_mul_cancel₀ _ hb0
    have eQ := hvf Q u b _ e (hRQ hf) (hQ.2.1 b.2) hQ1
    have eP := hvf P u b _ e (hcR.1 hf) (hP.2.1 b.2) hP1
    refine ⟨eQ ▸ vQ1 u u.2, ?_⟩
    rw [← eQ, res u u.2, eP]
    exact (hcR.2 _ hf).2
  · intro f hfP hfQ hf a' ha'
    obtain ⟨u, b, hb, rfl⟩ := hfrac f hf
    obtain ⟨hP1, hQ1, -⟩ := hb1 b hb
    have hb0 : (b : K') ≠ 0 := IntegralClosureLocalization.coe_ne_zero_of_notMem hb
    have e : (u : K') / b * b = u := div_mul_cancel₀ _ hb0
    haveI : IsDomain (UntiltRing V Q.ξ) := (hCy Q.ξ Q.dist).2.1
    haveI : IsDomain (UntiltRing V P.ξ) := (hCy P.ξ P.dist).2.1
    have NQ := hCy Q.ξ Q.dist
    have hmQ : Q.η ⟨_, hfQ⟩ * Q.η ⟨b, hQ.2.1 b.2⟩ = Q.η ⟨u, hQ.2.1 u.2⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext e
    have hmP : P.η ⟨_, hfP⟩ * P.η ⟨b, hP.2.1 b.2⟩ = P.η ⟨u, hP.2.1 u.2⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext e
    rw [hQ.2.2 b b.2, hQ.2.2 u u.2] at hmQ
    rw [hP.2.2 b b.2, hP.2.2 u u.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀] at hmP
    set y := ψ (G u) - a' * ψ (G b) with hy
    have hz : (Q.η ⟨_, hfQ⟩ - algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ a')) *
        algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ (G b))) =
        algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ y) := by
      rw [sub_mul, hmQ, hy, map_sub, map_mul, map_sub, map_mul]
    have hnb : untiltFieldNorm V Q.ξ (algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ (G b)))) = 1 := by
      have := hQ1
      unfold UntiltPoint.seminorm at this
      rw [dif_pos (hQ.2.1 b.2), hQ.2.2 b b.2] at this
      exact_mod_cast this
    have hnz := congrArg (untiltFieldNorm V Q.ξ) hz
    rw [NQ.2.2.1, hnb, mul_one, NQ.2.2.2.2.2.1, NQ.1, SchwarzLemma.untiltNorm_congr_of_span_eq V hQ.1.symm] at hnz
    rw [hnz, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.untiltNorm_lt_one_iff V hd]
    have hPm : a' * MvPowerSeries.constantCoeff (G b) - MvPowerSeries.constantCoeff (G u) ∈ Ideal.span {P.ξ} := by
      rw [← ha', ← map_mul, ← map_mul] at hmP
      rw [← Ideal.Quotient.eq]
      exact IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) hmP
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hPm
    have ey : y = (ψ (G u) - MvPowerSeries.constantCoeff (G u)) -
        (a' * MvPowerSeries.constantCoeff (G b) - MvPowerSeries.constantCoeff (G u)) -
        a' * (ψ (G b) - MvPowerSeries.constantCoeff (G b)) := by rw [hy]; ring
    rw [ey, ht]
    have ec : WittVector.constantCoeff (ψ (G u) - MvPowerSeries.constantCoeff (G u) - P.ξ * t -
        a' * (ψ (G b) - MvPowerSeries.constantCoeff (G b))) =
        WittVector.constantCoeff (ψ (G u) - MvPowerSeries.constantCoeff (G u)) - WittVector.constantCoeff (P.ξ * t) -
        WittVector.constantCoeff a' * WittVector.constantCoeff (ψ (G b) - MvPowerSeries.constantCoeff (G b)) := by
      simp only [map_sub, map_mul]
    rw [ec]
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_constantCoeff_apply_sub_lt_one V hψ (G u)
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_constantCoeff_mul_lt_one_of_isDistinguished V P.dist t
    have h3 : V.v (WittVector.constantCoeff a' * WittVector.constantCoeff (ψ (G b) - MvPowerSeries.constantCoeff (G b))) < 1 := by
      rw [V.v.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one _)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_constantCoeff_apply_sub_lt_one V hψ (G b))
    exact lt_of_le_of_lt (V.v.map_sub _ _) (max_lt (lt_of_le_of_lt (V.v.map_sub _ _) (max_lt h1 h2)) h3)
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.sameGeometricCenterOfOpenMove_of_openMovesEqUnitBallPoints (k : Type u) [CommRing k] [IsLocalRing k] (hMB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesEqUnitBallPoints k) (hNP : ExistsPosNormOfCenter k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameGeometricCenterOfOpenMove k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBaseWellBehaved hAC hCy F₀ N? l X' hb J P R hJ hPt hR hcR hconst Q hQ
  have hp : F₀.p = p := F₀.pe
  obtain ⟨A, 𝔭, h𝔭, rfl, n, π₀, h, G, hπ, -, ⟨ψ₀, hψ₀, hcP⟩, hmv, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.exists_chart_correspondsToBallPoints hMB hNP hBaseWellBehaved hAC hCy X' hb hJ hPt hR hcR hconst
  obtain ⟨ε, ψ, hψ, hQc⟩ := hmv Q hQ
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.sameGeometricCenter_of_correspondsToBallPoint hCy hπ h𝔭 hψ₀ hψ hcP hQc hcR

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint
