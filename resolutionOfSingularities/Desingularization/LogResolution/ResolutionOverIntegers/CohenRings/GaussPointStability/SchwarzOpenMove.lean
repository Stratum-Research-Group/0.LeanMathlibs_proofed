import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzClosedMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveSymmetry
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem v_inv_sub_one_lt_one (V : PerfectCompleteValuation p O) {c w : O} (hw : c * w = 1) (hw1 : V.v w = 1) (h : V.v (c - 1) < 1) :
    V.v (w - 1) < 1 := by
  have : w - 1 = -(w * (c - 1)) := by linear_combination hw
  rw [this, Valuation.map_neg, map_mul, hw1, one_mul]
  exact h
end

section
variable (k : Type u) [CommRing k]

theorem openMoveSymm_of_chartAxioms [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) : OpenMoveSymm k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC _ F₀ N? l X' hBase P Q hmove
  obtain ⟨hP, hQ, hmid, hv⟩ := hmove
  have hvs : ∀ i, ∃ (vb c : O), IsTiltAt Q (X'.v i) vb ∧ IsTiltAt P (X'.v i) (vb * c) ∧
      (if true then V.v (c - 1) < 1 else V.v c = 1) := by
    intro i
    obtain ⟨vb, cc, h1, h2, h3⟩ := hv i
    simp only [if_true] at h3
    have hVEqOne := v_eq_one_of_v_sub_one_lt_one h3
    obtain ⟨w, hw, hw1⟩ := ClosedOpenMoves.exists_mul_eq_one_of_valuation_eq_one V hVEqOne
    refine ⟨vb * cc, w, h2, ?_, ?_⟩
    · rw [mul_assoc, hw, mul_one]
      exact h1
    · simp only [if_true]
      exact v_inv_sub_one_lt_one V hw hw1 h3
  cases N? with
  | none =>
    obtain ⟨hξ, hf⟩ := hmid
    refine ⟨hQ, hP, ⟨hξ.symm, fun f => ⟨(hf f).1.symm, fun hQf hPf => ?_⟩⟩, hvs⟩
    obtain ⟨a, b, h1, h2, e1, e2⟩ := (hf f).2 hPf hQf
    exact ⟨a, b, h2, h1, e2, e1⟩
  | some N =>
    obtain ⟨c, j, j', τ, τ', hChartLiftP, hLQ, hSameChart, hdV⟩ := hmid
    simp only [if_true] at hdV
    have hr0 := untiltIdealNorm_nonneg X'.F.X X'.F.π P
    have hr1 : untiltIdealNorm X'.F.X X'.F.π P < 1 := hP.2.2.2
    have hN1 : 1 ≤ N := hBase.1
    have hdR : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < untiltIdealNorm X'.F.X X'.F.π P ^ N := by
      have := NNReal.coe_lt_coe.2 hdV
      rwa [Real.coe_toNNReal _ (pow_nonneg hr0 N)] at this
    have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < 1 := by
      have : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1 := lt_trans hdR (pow_lt_one₀ hr0 hr1 (by omega))
      exact_mod_cast this
    have hπ : untiltIdealNorm X'.F.X X'.F.π Q = untiltIdealNorm X'.F.X X'.F.π P := by
      rw [untiltIdealNorm_boundaryIdeal_eq_prod_pow hB hVr X' c hLQ hQ, untiltIdealNorm_boundaryIdeal_eq_prod_pow hB hVr X' c hChartLiftP hP, valuation_boundaryMonomial_eq_of_chartDistance_lt_one V c.C hChartLiftP.2.1 hLQ.2.1 hd1]
    have hsym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j' j = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' :=
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S) hAC c.C j j' j' τ τ' τ' hChartLiftP.2.1 hLQ.2.1 hLQ.2.1
        hSameChart hSameChart hd1 hd1).1
    refine ⟨hQ, hP, ⟨c, j', j, τ', τ, hLQ, hChartLiftP, ClosedMoveSupremum.isNear_symm_of_isLift hChartLiftP.2.1 hLQ.2.1 hSameChart, ?_⟩, hvs⟩
    simp only [if_true]
    rw [hsym, hπ]
    exact hdV

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma
