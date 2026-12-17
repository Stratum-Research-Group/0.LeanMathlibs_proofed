import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.UntiltPointRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace UntiltPointRestrictionToBase
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w w'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.isMoveLift_comp_baseMap (V : PerfectCompleteValuation p O) (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (J : S₁ →+* WittVector p O)
    (β : Fin nB → O) (τ : Fin n → O)
    (hbv : ∀ b, J (G.bv b) = WittVector.teichmuller p (β b)) (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C (J.comp G.ι₁) τ) :
    IsMoveLift V CB N ((J.comp G.ι₁).comp B.L.Φ) β (J.comp G.ψ) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB (J.comp G.ψ) (fun i => ∏ l, τ l ^ B.L.a i l) ∧ IsDistinguished V (J (G.ψ (CB.definingEquation p))) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB ((J.comp G.ι₁).comp B.L.Φ) (J.comp G.ψ) =
        V.v (∏ i, (fun i => ∏ l, τ l ^ B.L.a i l) i ^ CB.α i) ^ N *
          Finset.univ.sup (fun i => V.v (β i)) := by
  set j := J.comp G.ι₁ with hjdef
  set τB : Fin nB → O := fun i => ∏ l, τ l ^ B.L.a i l with hτB
  have hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB (j.comp B.L.Φ) τB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallIsometry.isLift_comp_logLift V B.L hj
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N (j.comp B.L.Φ) τB hB
  set c := (∏ i, τB i ^ CB.α i) ^ N with hc
  have hlt : V.v c < 1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one V CB _ τB hB N hN
  let I : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p c}
  have hT : j (baseMonomialPow p B N) ∈ I := Ideal.mem_span_singleton.mpr ⟨(W : WittVector p O), hW⟩
  have hJs : ∀ s, J (G.ι₁ s) = j s := fun s => rfl
  have hmemI : ∀ sB, J (G.ψ sB) - j (B.L.Φ sB) ∈ I := fun sB => by
    have hle : Ideal.span (Set.range fun i => G.ι₁ (baseMonomialPow p B N) * G.bv i) ≤ I.comap J := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_mul, hJs, hbv]
      exact I.mul_mem_right _ hT
    have h := hle (G.hψΦ sB)
    rw [Ideal.mem_comap, map_sub, hJs] at h
    exact h
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB (j.comp B.L.Φ) (J.comp G.ψ) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span c hlt fun sB => Ideal.span_mono (by simp) (hmemI sB)
  have hmt : ∀ i, (J.comp G.ψ) (CB.coord i) = (j.comp B.L.Φ) (CB.coord i) + (j.comp B.L.Φ) (CB.logFactor i) *
      (j.comp B.L.Φ) (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i) := fun i => by
    simp only [RingHom.comp_apply]
    rw [G.hψ i, map_add, map_mul, map_mul, hJs, hJs, hJs, hbv]
  have hmv : IsMoveLift V CB N (j.comp B.L.Φ) β (J.comp G.ψ) := ⟨hsc, hmt⟩
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB (J.comp G.ψ) τB := by
    refine ⟨fun i hi => ?_, hB.2.1, hB.2.2⟩
    obtain ⟨w, hw, he⟩ := hB.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p c * ((W : WittVector p O) * WittVector.teichmuller p (β i))),
      hw.mul (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
    rw [hmt i, hW]
    unfold StrictLogChart.logFactor
    rw [if_pos hi, he]
    ring
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB (J.comp G.ψ) τB hlift
  have hprops := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.isLift_and_chartDistance_of_isMoveLift V CB N hN hB hmv hD
  exact ⟨hmv, hlift, hD, hprops.2⟩

end

end UntiltPointRestrictionToBase
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
