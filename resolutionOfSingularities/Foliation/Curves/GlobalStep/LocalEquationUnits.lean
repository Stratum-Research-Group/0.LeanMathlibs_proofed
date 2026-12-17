import Foliation.Curves.GlobalStep.DerivPowerComparison
import Foliation.Curves.GlobalStep.PreGoodOpenSets
import Foliation.Curves.GlobalStep.PreGoodStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem isDeltaLocalEquation_ratio_isUnit {D : Derivation k K K} {X W : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) {m : ℕ}
    (hm : 0 < m) {R : Subalgebra k K} (hRW : R ∈ W) {g t : K} (hg : IsDeltaLocalEquation D X W m R g)
    (htR : IsDeltaLocalEquation D X W m R t) : g / t ∈ R ∧ t / g ∈ R := by
  have := perfectBaseField_of_charZero' k
  have hWv := isVariety_of_isPrincipalizingBlowupModel hX.1 hW
  have ht0 := htR.1
  have hg0 := hg.1
  obtain ⟨OX, hOX, hdR₁⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hRW
  obtain ⟨Ax, -, hOXAx, -, l, hlAx⟩ := hX.2.2.2 OX hOX
  have hl : IsLocalGeneratorAt k D OX l := hlAx OX hOXAx
  have hOXR : OX ≤ R := hdR₁.1
  set u := g * t⁻¹ with hu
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
    have heq : ν g = ν t := by
      by_cases hlc : InLogCanonicalLocus k D R₀
      · rw [h1 hlc, h3 hlc]
      · have hOXξ : OX ≤ ξ := le_trans hOXR hξW.2
        obtain ⟨R', ⟨hR'sp, hdR'⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hloc hOXξ
        have hR'X := (((ChartProperties.normalVarietyProperties k).gen hX.1 hOX).1 hR'sp).1
        have hR'R₀ : R' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hR'X hR₀ hloc hdR' hdR₀
        rw [hR'R₀] at hR'sp
        have hl' := isLocalGeneratorAt_of_mem_spec hX.1 hOX hR'sp hl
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
  refine ⟨by rw [div_eq_mul_inv]; exact huR, ?_⟩
  have : t / g = u⁻¹ := by rw [hu, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rw [this]; exact huR'

end
end Foliation.Curves.GlobalStep
