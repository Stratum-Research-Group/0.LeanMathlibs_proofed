import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TwistedComponentNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ValuationSums.ValuationOfZpowSum
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_eq_mul_p_of_coeff_zero (x : WittVector p O) (h : x.coeff 0 = 0) : ∃ z : WittVector p O, x = z * p := by
  have hx : x = WittVector.verschiebung (x.shift 1) := by
    have := WittVector.eq_iterate_verschiebung (x := x) (n := 1) (fun i hi => by
      have : i = 0 := by omega
      subst this; exact h)
    simpa using this
  obtain ⟨z, hz⟩ := (WittVector.frobenius_bijective p O).2 (x.shift 1)
  refine ⟨z, ?_⟩
  rw [hx, ← hz, WittVector.verschiebung_frobenius]

def oneUnits (V : PerfectCompleteValuation p O) : Subgroup Oˣ where
  carrier := {a | V.v ((a : O) - 1) < 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    have e : (a : O) * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (V.v.map_add _ _) (max_lt ?_ ha)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) hb
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have e : ((a⁻¹ : Oˣ) : O) - 1 = ((a⁻¹ : Oˣ) : O) * -((a : O) - 1) := by
      rw [mul_neg, mul_sub, Units.inv_mul, mul_one]; ring
    rw [e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) ha

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable abbrev toUntiltField (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : WittVector p O →+* UntiltField V ξ :=
  (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp (Ideal.Quotient.mk _)

noncomputable abbrev teichmullerUnitsHom (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : Oˣ →* (UntiltField V ξ)ˣ :=
  Units.map ((toUntiltField V ξ).toMonoidHom.comp (WittVector.teichmuller p))

theorem teichmullerCharValue_eq_prod_teichmullerUnitsHom_zpow (V : PerfectCompleteValuation p O) (ξ : WittVector p O) {J : ℕ} (θ : Fin J → Oˣ) (l : Fin J → ℤ) :
    teichmullerCharValue V ξ θ l = ((∏ k, teichmullerUnitsHom V ξ (θ k) ^ l k : (UntiltField V ξ)ˣ) : UntiltField V ξ) := by
  have h : ∀ U : (WittVector p O)ˣ, toUntiltField V ξ (U : WittVector p O) =
      ((Units.map (toUntiltField V ξ).toMonoidHom U : (UntiltField V ξ)ˣ) : UntiltField V ξ) := fun U => rfl
  show toUntiltField V ξ _ = _
  rw [h, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_zpow]
  congr 1

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem component_norm_le_sup_teichmuller_twisted_sum (V : PerfectCompleteValuation p O) : ComponentNormLeOfTwistedSumBound V := by
  intro _ ξ hξ J L c B hB l hl
  obtain ⟨h1, hdom, hmul, hadd, hz, h6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  have hU := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have := hdom
  let w := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupremumOverUnits.valuationOfMulUltrametric (untiltFieldNorm V ξ) hmul hadd hz
  have hwC : ∀ z, w z = untiltFieldNorm V ξ z := fun z => rfl
  have hw : ∀ x, w (toUntiltField V ξ x) = untiltNorm V ξ x := fun x => by
    rw [hwC]; show untiltFieldNorm V ξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x)) = _; rw [h6, h1]
  have hwle : ∀ x, w (toUntiltField V ξ x) ≤ 1 := fun x => (hw x).trans_le (hU.2.2.2.2.2.1 x)
  obtain ⟨a0, u0, ha0, hu0, hξe⟩ := hξ
  have hmk : toUntiltField V ξ ξ = 0 := by
    show algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ ξ) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ), map_zero]
  have hunit : w (toUntiltField V ξ u0) = 1 := by
    obtain ⟨U, rfl⟩ := hu0
    have e : w (toUntiltField V ξ U) * w (toUntiltField V ξ ((U⁻¹ : (WittVector p O)ˣ) : WittVector p O)) = 1 := by
      rw [← map_mul, ← map_mul, U.mul_inv, map_one, map_one]
    apply le_antisymm (hwle _)
    calc (1 : ℝ≥0) = _ := e.symm
      _ ≤ w (toUntiltField V ξ U) * 1 := mul_le_mul' le_rfl (hwle _)
      _ = _ := mul_one _
  have hp : w (toUntiltField V ξ p) = V.v a0 := by
    have e : toUntiltField V ξ p * toUntiltField V ξ u0 = - toUntiltField V ξ (WittVector.teichmuller p a0) := by
      have := congrArg (toUntiltField V ξ) hξe
      rw [hmk, map_add, map_mul] at this
      linear_combination -this
    have := congrArg w e
    rw [map_mul, hunit, mul_one, Valuation.map_neg, hw (WittVector.teichmuller p a0), hU.1] at this
    exact this
  set ρ₀ := w (toUntiltField V ξ p) with hρ₀def
  have hρ₀ : ρ₀ < 1 := hp ▸ ha0
  have hval : ∀ ρ : ℝ≥0, ρ₀ < ρ → ρ < 1 →
      ∃ t ∈ teichmullerUnitsHom V ξ '' (oneUnits V : Set Oˣ), w ((t : UntiltField V ξ) - 1) = ρ := by
    intro ρ hρ0 hρ1
    obtain ⟨a, ha⟩ := V.exists_val ρ (lt_of_le_of_lt zero_le hρ0) hρ1.le
    have hva : V.v a < 1 := ha ▸ hρ1
    have hv1a : V.v (1 + a) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by simpa using hva)]; simp
    have hU1 : IsUnit (1 + a) := isUnit_of_dvd_one (V.dvd_of_le 1 (1 + a) (by rw [hv1a, map_one]))
    refine ⟨teichmullerUnitsHom V ξ hU1.unit, ⟨hU1.unit, ?_, rfl⟩, ?_⟩
    · show V.v (((hU1.unit : Oˣ) : O) - 1) < 1
      simpa using hva
    obtain ⟨z, hz⟩ := exists_eq_mul_p_of_coeff_zero
      (WittVector.teichmuller p (1 + a) - 1 - WittVector.teichmuller p a) (by
        rw [← WittVector.constantCoeff_apply, map_sub, map_sub, map_one]
        simp [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero])
    have e : ((teichmullerUnitsHom V ξ hU1.unit : (UntiltField V ξ)ˣ) : UntiltField V ξ) - 1 =
        toUntiltField V ξ (WittVector.teichmuller p a) + toUntiltField V ξ z * toUntiltField V ξ p := by
      show toUntiltField V ξ (WittVector.teichmuller p (1 + a)) - 1 = _
      rw [← map_mul, ← hz, map_sub, map_sub, map_one]; ring
    rw [e, Valuation.map_add_eq_of_lt_left, hw, hU.1, ha]
    rw [map_mul, hw (WittVector.teichmuller p a), hU.1, ha]
    calc w (toUntiltField V ξ z) * ρ₀ ≤ 1 * ρ₀ := mul_le_mul' (hwle z) le_rfl
      _ = ρ₀ := one_mul _
      _ < ρ := hρ0
  by_contra hlt
  push Not at hlt
  rcases lt_or_ge B 0 with hB0 | hB0
  · have := hB (fun _ => 1) (fun k => by simp)
    exact absurd (lt_of_le_of_lt (NNReal.coe_nonneg _) (lt_of_le_of_lt this hB0)) (lt_irrefl 0)
  · let r : ℝ≥0 := ⟨B, hB0⟩
    have hr : r < w (c l) := by rw [hwC, ← NNReal.coe_lt_coe]; exact hlt
    obtain ⟨e, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupremumOverUnits.exists_injOn_weighted_sum J L
    obtain ⟨t, ⟨θ0, hθ0, rfl⟩, -, hsum⟩ := Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.TwistedSums.ValuationOfSums.exists_mem_lt_valuation_sum_zpow_mul_of_injOn w _ ρ₀ hρ₀ hval L c
      (fun l : Fin J → ℤ => ∑ k, e k * l k) he l hl r hr
    have hBθ := hB (fun k => θ0 ^ e k) (fun k => (oneUnits V).zpow_mem hθ0 (e k))
    have heq : ∑ l' ∈ L, teichmullerCharValue V ξ (fun k => θ0 ^ e k) l' * c l' =
        ∑ l' ∈ L, ((teichmullerUnitsHom V ξ θ0 ^ (∑ k, e k * l' k) : (UntiltField V ξ)ˣ) : UntiltField V ξ) * c l' := by
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [teichmullerCharValue_eq_prod_teichmullerUnitsHom_zpow]
      congr 3
      simp_rw [map_zpow, ← zpow_mul]
      exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupremumOverUnits.prod_zpow_eq_zpow_sum _ _ _
    rw [heq] at hBθ
    rw [hwC, ← NNReal.coe_lt_coe] at hsum
    exact absurd (lt_of_lt_of_le hsum hBθ) (lt_irrefl _)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
