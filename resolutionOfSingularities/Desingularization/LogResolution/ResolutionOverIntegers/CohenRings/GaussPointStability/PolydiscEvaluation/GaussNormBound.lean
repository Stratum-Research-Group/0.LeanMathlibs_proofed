import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.DistinguishedMap
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.exists_ballRadius_le_v {n : ℕ} (ε : Fin n → O) (hε : ∀ i, V.v (ε i) < 1) :
    ∃ ρ : O, ρ ≠ 0 ∧ V.v ρ < 1 ∧ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε ≤ V.v ρ := by
  have hrad : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < 1 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius
    exact (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0) < 1)).2 fun i _ => hε i
  have hpos : (0 : ℝ≥0) < max (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε) (1 / 2) :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨ρ, hρ⟩ := V.exists_val _ hpos (max_le hrad.le (by norm_num))
  refine ⟨ρ, fun h0 => ?_, ?_, ?_⟩
  · rw [h0, map_zero] at hρ
    exact (ne_of_lt hpos) hρ
  · rw [hρ]
    exact max_lt hrad (by norm_num)
  · rw [hρ]
    exact le_max_left _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltNorm_le_gaussNorm {n : ℕ} (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1)
    (hρ0 : ρ ≠ 0) (hρ1 : V.v ρ < 1) (f : MvPowerSeries (Fin n) (WittVector p O)) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hq : IsOpenUnitBallPoint V ε ψ)
    (hrad : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε ≤ V.v ρ) :
    untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ f) := by
  have L2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.gaussNormLaurentIsLUB V n π₀ ρ h 0
    (Finsupp.single (0 : Fin 0 →₀ ℤ) f) hπ hρ0 hρ1
  have v1 := L2.1 ⟨(ε, ψ, fun i => i.elim0), ⟨hq, hrad⟩, rfl⟩
  have hval : ((Finsupp.single (0 : Fin 0 →₀ ℤ) f).sum fun J g => ψ g *
      ((∏ i, (Units.map (WittVector.teichmuller p) ((fun i : Fin 0 => i.elim0) i)) ^ (J i) :
        (WittVector p O)ˣ) : WittVector p O)) = ψ f := by
    rw [Finsupp.sum_single_index (by simp)]
    simp
  simp only at v1
  rw [hval] at v1
  refine v1.trans (Finset.sup_le fun J hJ => ?_)
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hJ)
  rw [Finsupp.single_eq_same]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltNorm_coeff_le_of_evalLaurent_le {n l : ℕ} (π₀ : O) (hπ : V.v π₀ < 1) (h : MvPowerSeries (Fin n) (WittVector p O))
    (G : LaurentPowerSeries p O n l) (r : ℝ≥0)
    (hG : ∀ q : PolydiscPoint p O n l, IsOpenUnitBallPoint V q.1 q.2.1 → untiltNorm V (q.2.1 (distinguishedPowerSeries π₀ h)) (evalLaurent G q) ≤ r)
    (m : Fin l →₀ ℤ) (hm : m ∈ G.support) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hq : IsOpenUnitBallPoint V ε ψ) :
    untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (G m)) ≤ r := by
  obtain ⟨ρ, hρ0, hρ1, hrad⟩ := exists_ballRadius_le_v ε hq.1
  have L1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.gaussNormLaurentIsLUB V n π₀ ρ h l G hπ hρ0 hρ1
  have g1 : G.support.sup (fun J => gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ (G J))) ≤ r := by
    apply L1.2
    rintro _ ⟨q, ⟨hq1, -⟩, rfl⟩
    exact hG q hq1
  have g2 :=
    (Finset.le_sup (f := fun J => gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ (G J))) hm).trans g1
  exact (untiltNorm_le_gaussNorm π₀ ρ h hπ hρ0 hρ1 (G m) ε ψ hq hrad).trans g2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.exists_eq_teichmuller_mul_add_distinguished_mul {n : ℕ} (π₀ : O) (hπ : V.v π₀ < 1) (h : MvPowerSeries (Fin n) (WittVector p O))
    (a₀ : O) (ha : a₀ ≠ 0) (f : MvPowerSeries (Fin n) (WittVector p O))
    (hf : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a₀) :
    ∃ g k : MvPowerSeries (Fin n) (WittVector p O),
      f = algebraMap (WittVector p O) _ (WittVector.teichmuller p a₀) * g + distinguishedPowerSeries π₀ h * k := by
  have hw := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall V n π₀ h f a₀ hπ ha hf
  obtain ⟨g, k, hgk⟩ := Ideal.mem_span_pair.mp hw
  exact ⟨g, k, by rw [← hgk]; ring⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
