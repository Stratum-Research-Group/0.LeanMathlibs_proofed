import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.FormalExpansionLinearCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLiftFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.LogChartEstimate
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.PartialDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.LeadingVariableDivision end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.LeadingVariableDivision

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance MvPowerSeries NNReal

universe u w w₂

namespace LogJacobianEstimate
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.LeadingVariableDivision

section
variable {p : ℕ} {n₂ n'' : ℕ} {S₂ : Type w₂} {S'' : Type w} [CommRing S₂] [CommRing S'']

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogJacobianEstimate.derivation_mul_logFactor_eq_mul_normalizedLogJacobian (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂) (C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S'') (Ψ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C₂ C'')
    (D : Fin n'' → Derivation ℤ S'' S'') (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.IsPartialDerivations C'' D) (i : Fin n₂) (l : Fin n'') :
    D l (Ψ.Φ (C₂.coord i)) * C''.logFactor l = Ψ.Φ (C₂.logFactor i) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian Ψ D i l := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian
  by_cases hi : i ∈ C₂.xs
  · have hν2 : C₂.logFactor i = C₂.coord i := by simp [StrictLogChart.logFactor, hi]
    rw [if_pos hi, hν2, Ψ.hx i hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hP : C''.logFactor l * D l (∏ m, C''.coord m ^ Ψ.a i m) = (Ψ.a i l : S'') * ∏ m, C''.coord m ^ Ψ.a i m :=
      mul_derivation_prod_pow_eq (D l) C''.coord (Ψ.a i) l (C''.logFactor l) (fun m => hD l m) (by
        by_cases hl : l ∈ C''.xs
        · right; simp [StrictLogChart.logFactor, hl]
        · left; exact Ψ.a_zero i l hl)
    have hu : Ψ.u i * (((Ψ.u_unit i).unit⁻¹ : S''ˣ) : S'') = 1 := (Ψ.u_unit i).mul_val_inv
    linear_combination (Ψ.u i) * hP - ((∏ m, C''.coord m ^ Ψ.a i m) * C''.logFactor l * D l (Ψ.u i)) * hu
  · have hν2 : C₂.logFactor i = 1 := by simp [StrictLogChart.logFactor, hi]
    rw [if_neg hi, hν2, map_one]
    ring

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogJacobianEstimate.untiltNorm_sum_le (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) {ι : Type*}
    (s : Finset ι) (f : ι → WittVector p O) (r : ℝ≥0) (hf : ∀ x ∈ s, untiltNorm V ξ (f x) ≤ r) :
    untiltNorm V ξ (∑ x ∈ s, f x) ≤ r := by
  classical
  obtain ⟨-, -, hadd, -, hzero, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, (hzero 0).mpr (Ideal.zero_mem _)]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hadd _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

end

end LogJacobianEstimate

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogJacobianEstimate Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.LeadingVariableDivision

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.logLiftTaylorEstimate {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p] (V : PerfectCompleteValuation p O) (n₂ n'' : ℕ) (S₂ : Type w₂) (S'' : Type w) [CommRing S₂]
    [CommRing S''] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogLiftTaylorEstimate V n₂ n'' S₂ S'' := by
  intro C₂ C'' Ψ D hD j τ J ε ψ hj hJ hψ hdist i
  obtain ⟨J₂, hJ₂⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n₂ S₂ C₂ (j.comp Ψ.Φ)).1
  obtain ⟨-, E, hE0, hEt, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.logLiftFormalExpansionFunctorial V n₂ n'' S₂ S'' C₂ C'' Ψ j τ J J₂ hj hJ hJ₂
  set c : Fin n'' → WittVector p O := fun l => coeff (Finsupp.single l 1) (E i) with hc
  set H : MvPowerSeries (Fin n'') (WittVector p O) :=
    E i - ∑ l, MvPowerSeries.C (c l) * X l with hH
  have hH0 : constantCoeff H = 0 := by
    simp [hH, hE0]
  have hH1 : ∀ l, coeff (Finsupp.single l 1) H = 0 := by
    intro l
    classical
    simp only [hH, map_sub, map_sum, coeff_C_mul, coeff_X]
    rw [Finset.sum_eq_single l]
    · simp [hc]
    · intro b _ hb
      rw [if_neg (fun h => hb (Finsupp.single_left_injective one_ne_zero h).symm), mul_zero]
    · simp
  have hψH : ψ (E i) = ∑ l, c l * WittVector.teichmuller p (ε l) + ψ H := by
    have : E i = ∑ l, MvPowerSeries.C (c l) * X l + H := by rw [hH]; ring
    rw [this, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hψ.2 l]
    congr 1
    exact ψ.commutes (c l)
  have hcoef : ∀ l, j (Ψ.Φ (C₂.logFactor i)) * c l = j (Ψ.Φ (C₂.logFactor i)) * j (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian Ψ D i l) := by
    intro l
    classical
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.formalExpansionLinearCoeffEq p O n'' S'' C'' D hD j J hJ (Ψ.Φ (C₂.coord i)) l
    rw [hEt i, map_add, ← MvPowerSeries.c_eq_algebraMap, coeff_C,
      if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), zero_add, coeff_C_mul] at h
    rw [← map_mul, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogJacobianEstimate.derivation_mul_logFactor_eq_mul_normalizedLogJacobian C₂ C'' Ψ D hD i l, map_mul, ← h]
  have hQ : ψ (J (Ψ.Φ (C₂.coord i))) - j (Ψ.Φ (C₂.coord i)) -
      j (Ψ.Φ (C₂.logFactor i)) * ∑ l, j (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian Ψ D i l) * WittVector.teichmuller p (ε l) =
      j (Ψ.Φ (C₂.logFactor i)) * ψ H := by
    have hs : j (Ψ.Φ (C₂.logFactor i)) * ∑ l, c l * WittVector.teichmuller p (ε l) =
        j (Ψ.Φ (C₂.logFactor i)) * ∑ l, j (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian Ψ D i l) * WittVector.teichmuller p (ε l) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, hcoef l, mul_assoc]
    rw [hEt i, map_add, map_mul, ψ.commutes, ψ.commutes, hψH]
    linear_combination hs
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hdist
  rw [hQ, hN.2.1, mul_comm]
  gcongr
  rw [eq_sum_X_mul_X_mul_divXOfLeadingVar H hH0 hH1, map_sum]
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogJacobianEstimate.untiltNorm_sum_le V hdist _ _ _ fun m _ => ?_
  rw [map_sum]
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogJacobianEstimate.untiltNorm_sum_le V hdist _ _ _ fun k _ => ?_
  rw [map_mul, map_mul, hψ.2 m, hψ.2 k, hN.2.1, hN.2.1, hN.1, hN.1, sq]
  have hm : V.v (ε m) ≤ ballRadius V ε := Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ m)
  have hk : V.v (ε k) ≤ ballRadius V ε := Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ k)
  calc V.v (ε m) * V.v (ε k) * untiltNorm V _ (ψ (divXOfLeadingVar (divXOfLeadingVar H m) k))
      ≤ ballRadius V ε * ballRadius V ε * 1 := by gcongr; exact hN.2.2.2.2.2.1 _
    _ = ballRadius V ε * ballRadius V ε := mul_one _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
