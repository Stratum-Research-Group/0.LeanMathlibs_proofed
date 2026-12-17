import Foliation.Curves.GlobalStep.DivisorialOrdersAndGenerators

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

theorem preGoodOfOrderBoundsOnDivisor : PreGoodOfOrderBoundsOnDivisor.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV m hm c t hc0 ht hR hL
  have := perfectBaseField_of_charZero' k
  have hWv := isVariety_of_isPrincipalizingBlowupModel hX hW

  have hA : ∀ R ∈ V, IsDeltaLocalEquation D X W m R (t R) := by
    intro R hRV
    obtain ⟨ht0, htv⟩ := ht R hRV
    refine ⟨ht0, fun E hE hRE ν hν OX hOX hd => ?_⟩
    have hEV : E ∈ V := mem_open_of_generisation hWv hV hRV hE.1 hRE
    have hval := htv E hE hRE ν hν
    have hdomOX : Dominates E OX := dominates_of_valuationDominates hν hd
    refine ⟨fun hlc => ?_, fun hlc l hl => ?_⟩
    · have hnZ : E ∉ preimageNonGoodLocus D X W := by
        rintro ⟨-, R₀, hR₀, hdom, hnlc⟩
        have h := hX.2 R₀ hR₀ OX hOX E (mem_or_inv_mem_of_isNormalizedValuationOf hν) hdom hdomOX
        rw [h] at hnlc
        exact hnlc hlc
      rw [hval, hc0 E hE hEV hnZ]; rfl
    · have hZ : E ∈ preimageNonGoodLocus D X W := ⟨hE.1, OX, hOX, hdomOX, hlc⟩
      have hall := hR E hE hEV hZ ν hν OX hOX hd l hl
      have hle := hL ν (isDivisorial_normalisedVal_of_isPrimeDivisorPoint hWv hE hν) E hEV
        (valuationDominates_of_dominates'' hν ⟨le_rfl, subset_rfl⟩) hZ OX hOX hd l hl
      have htE := (ht E hEV).2 E hE le_rfl ν hν
      rw [htE] at hle
      obtain ⟨f, hf, hfle⟩ := hle
      rw [hval]
      exact ⟨hall, f, hf, le_antisymm hfle (hall f hf)⟩

  refine ⟨⟨hV, m, hm, fun R hRV => ⟨t R, hA R hRV⟩,
    fun μ hμ R hRV hcR hZ OX hOX hd l hl g hg => ?_⟩, hA⟩
  have hle := hL μ hμ R hRV hcR hZ OX hOX hd l hl
  have hRW : R ∈ W := hV.1 hRV
  have htR := hA R hRV
  have ht0 := htR.1
  have hg0 := hg.1
  set u := g * (t R)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hg0 (inv_ne_zero ht0)

  have hk := hμ.1
  obtain ⟨R₁, hR₁, hdR₁⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hRW
  have hdomμR := nonnegSubalgebraOfAddValuation_dominates μ hk hcR
  have hdomμOX := nonnegSubalgebraOfAddValuation_dominates μ hk hd
  have hR₁OX : R₁ = OX :=
    hX.2 R₁ hR₁ OX hOX _ (mem_or_inv_mem_nonnegSubalgebraOfAddValuation μ hk) (dominates_trans' hdomμR hdR₁) hdomμOX
  have hOXR : OX ≤ R := hR₁OX ▸ hdR₁.1

  have key : ∀ ξ ∈ spec R, IsDiscreteValuationRing ξ → u ∈ ξ ∧ u⁻¹ ∈ ξ := by
    intro ξ hξ hdvr
    have hξW : ξ ∈ W ∧ R ≤ ξ := ((ChartProperties.normalVarietyProperties k).gen hWv hRW).1 hξ
    obtain ⟨Aξ, hAξ, hξA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hξW.1
    obtain ⟨hloc, -, hfrac, -, hfr, -, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).pt ⟨Aξ, hAξ, hξA⟩
    have := hfr
    have := hdvr
    have hisval := (ChartProperties.krullProperty k).val hfrac hdvr
    obtain ⟨ν, hν⟩ := exists_isNormalizedValuationOf_of_dvr_valuationRing ξ hisval
    have hPD : IsPrimeDivisorPoint W ξ := ⟨hξW.1, IsDiscreteValuationRing.ringKrullDim_eq_one ξ⟩
    obtain ⟨R₀, hR₀, hdR₀⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hξW.1
    have hvd := valuationDominates_of_dominates'' hν hdR₀
    obtain ⟨h1, h2⟩ := hg.2 ξ hPD hξW.2 ν hν R₀ hR₀ hvd
    obtain ⟨h3, h4⟩ := htR.2 ξ hPD hξW.2 ν hν R₀ hR₀ hvd
    have heq : ν g = ν (t R) := by
      by_cases hlc : InLogCanonicalLocus k D R₀
      · rw [h1 hlc, h3 hlc]
      · have hOXξ : OX ≤ ξ := le_trans hOXR hξW.2
        obtain ⟨R', ⟨hR'sp, hdR'⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hloc hOXξ
        have hR'X := (((ChartProperties.normalVarietyProperties k).gen hX hOX).1 hR'sp).1
        have hR'R₀ : R' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hX hR'X hR₀ hloc hdR' hdR₀
        rw [hR'R₀] at hR'sp
        have hl' := isLocalGeneratorAt_of_mem_spec hX hOX hR'sp hl
        have p1 := h2 hlc l hl'
        have p2 := h4 hlc l hl'
        obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hg0
        obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν ht0
        rw [ha] at p1 ⊢; rw [hb] at p2 ⊢
        have p1' : OrderOfDerivationEq ν (fun a => l * D a) (1 * m) (a : WithTop ℤ) := by rwa [one_mul]
        have hab := orderOfDerivationEq_index_mul_unique hm Nat.one_pos p1' p2
        simp only [Nat.cast_one, one_mul] at hab
        rw [hab]
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν ht0
    have hν0 : ν u = 0 := by
      rw [hu, AddValuation.map_mul, heq, hb, val_inv_eq_neg_intCast ν hb, ← WithTop.coe_add]
      simp
    refine ⟨(mem_iff_val_nonneg hν u).2 (by rw [hν0]), (mem_iff_val_nonneg hν _).2 ?_⟩
    rw [AddValuation.map_inv, hν0, neg_zero]
  obtain ⟨Ar, hAr, hRAr, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hRW
  have hpt : IsPoint R := ⟨Ar, hAr, hRAr⟩
  have huR : u ∈ R := ((ChartProperties.krullProperty k).mem hpt).2 (fun ξ hξ hd => (key ξ hξ hd).1)
  have huR' : u⁻¹ ∈ R := ((ChartProperties.krullProperty k).mem hpt).2 (fun ξ hξ hd => (key ξ hξ hd).2)
  have hμu : μ u = 0 := by
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero μ hu0
    have e1 := (hcR u huR).1
    have e2 := (hcR u⁻¹ huR').1
    rw [ha] at e1; rw [val_inv_eq_neg_intCast μ ha] at e2
    have : (0 : ℤ) ≤ a := by exact_mod_cast e1
    have : (0 : ℤ) ≤ -a := by exact_mod_cast e2
    rw [ha]; exact_mod_cast (by omega : a = 0)
  have hgu : g = u * t R := by rw [hu, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
  rw [hgu, AddValuation.map_mul, hμu, zero_add]
  exact hle

end Foliation.Curves.GlobalStep
