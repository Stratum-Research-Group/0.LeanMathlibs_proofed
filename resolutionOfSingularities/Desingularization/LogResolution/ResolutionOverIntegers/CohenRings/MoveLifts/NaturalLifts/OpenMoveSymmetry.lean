import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MonomialNormAlongMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzOpenMove
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

abbrev IsOpenMoveSymmetric (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : Prop := OpenMoveSymm Λ p κ red s t φ

namespace BoundaryIdealNormUnderMoves

theorem v_sub_one_lt_one_of_mul_eq_one {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) {c w : O} (hw : c * w = 1) (hw1 : V.v w = 1) (h : V.v (c - 1) < 1) : V.v (w - 1) < 1 := by
  have hrw : w - 1 = -(w * (c - 1)) := by linear_combination hw
  rw [hrw, Valuation.map_neg, map_mul, hw1, one_mul]
  exact h

end BoundaryIdealNormUnderMoves

theorem isOpenMoveSymmetric (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : IsOpenMoveSymmetric Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V hN O _ _ _ Vp hTC hAC hS P Q hPV hM
  have := hW.noeth
  refine ⟨?_, BoundaryIdealNormUnderMoves.untiltIdealNorm_pullback_boundaryIdeal_eq_of_isMove hS hPV hM⟩
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ
  have hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties Λ hB (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms Λ hB)
  obtain ⟨hP, hQ, hmid, hv⟩ := hM
  have hvs : ∀ i, ∃ (vb c : O), IsTiltAt Q (X'.v i) vb ∧ IsTiltAt P (X'.v i) (vb * c) ∧
      (if true then Vp.v (c - 1) < 1 else Vp.v c = 1) := by
    intro i
    obtain ⟨vb, cc, h1, h2, h3⟩ := hv i
    simp only [if_true] at h3
    have hVEqOne := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.v_eq_one_of_v_sub_one_lt_one h3
    obtain ⟨w, hw, hw1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.exists_mul_eq_one_of_valuation_eq_one Vp hVEqOne
    refine ⟨vb * cc, w, h2, ?_, ?_⟩
    · rw [mul_assoc, hw, mul_one]
      exact h1
    · simp only [if_true]
      exact BoundaryIdealNormUnderMoves.v_sub_one_lt_one_of_mul_eq_one Vp hw hw1 h3
  obtain ⟨c, j, j', τ, τ', hChartLiftP, hLQ, hTiltUniformlyNear, hdV⟩ := hmid
  simp only [if_true] at hdV
  have hr0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.untiltIdealNorm_nonneg X'.F.X X'.F.π P
  have hr1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P < 1 := hP.2.2.2
  have hdR : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' : ℝ) < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P ^ N := by
    have h0 := NNReal.coe_lt_coe.2 hdV
    rwa [Real.coe_toNNReal _ (pow_nonneg hr0 N)] at h0
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' < 1 := by
    have h0 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' : ℝ) < 1 := lt_trans hdR (pow_lt_one₀ hr0 hr1 (by omega))
    exact_mod_cast h0
  have hπ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltIdealNorm_boundaryIdeal_eq_prod_pow hB hVr X' c hLQ hQ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltIdealNorm_boundaryIdeal_eq_prod_pow hB hVr X' c hChartLiftP hP,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.valuation_boundaryMonomial_eq_of_chartDistance_lt_one Vp c.C hChartLiftP.2.1 hLQ.2.1 hd1]
  have hsym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j' j = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S) hAC c.C j j' j' τ τ' τ' hChartLiftP.2.1 hLQ.2.1 hLQ.2.1 hTiltUniformlyNear hTiltUniformlyNear hd1 hd1).1
  refine ⟨hQ, hP, ⟨c, j', j, τ', τ, hLQ, hChartLiftP, ClosedMoveSupremum.isNear_symm_of_isLift hChartLiftP.2.1 hLQ.2.1 hTiltUniformlyNear, ?_⟩, hvs⟩
  simp only [if_true]
  rw [hsym, hπ]
  exact hdV

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
