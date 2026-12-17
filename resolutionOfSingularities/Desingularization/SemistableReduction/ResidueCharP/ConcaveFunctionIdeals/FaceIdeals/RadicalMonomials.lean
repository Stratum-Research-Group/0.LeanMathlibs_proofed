import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.UnitFace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace UnitFaces

theorem nonunitMonomialsMemRadical_of_monomialEqUnitMulTerm {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk) : NonunitMonomialsMemRadical vk := by
  intro K _ _ π R hR C m hm
  obtain ⟨q, hq, h0, hU⟩ := hMonomialEqUnitMulTerm K π R hR C m hm.2
  have ht0 : monomialTerm C.e q ≠ 0 := by
    simp only [monomialTerm]
    exact mul_ne_zero (by simpa using h0) (Units.ne_zero _)
  have hu : (q.1⁻¹, -q.2) ∉ C.monoid := by
    intro hinv
    apply hm.1.2
    have h1 : monomialTerm C.e q * monomialTerm C.e (q.1⁻¹, -q.2) = 1 := by
      rw [← LogChartsNearGoodPoints.monomialTerm_mul]
      have e : ((q.1 * ((q.1⁻¹, -q.2) : k × (Fin C.r → ℤ)).1, q.2 + ((q.1⁻¹, -q.2) : k × (Fin C.r → ℤ)).2) : k × (Fin C.r → ℤ)) = (1, 0) :=
        Prod.ext (mul_inv_cancel₀ h0) (add_neg_cancel _)
      rw [e, LogChartsNearGoodPoints.monomialTerm_const, map_one]
    have hUt : IsUnitIn R (monomialTerm C.e q) :=
      ⟨LogChartsNearGoodPoints.monomialTerm_mem C hq, ht0, by rw [← eq_inv_of_mul_eq_one_right h1]; exact LogChartsNearGoodPoints.monomialTerm_mem C hinv⟩
    have := LogChartsNearGoodPoints.isUnitIn_mul hU hUt
    rwa [div_mul_cancel₀ m ht0] at this
  refine ⟨hm.1.1, 1, ?_⟩
  rw [pow_one]
  have hx : (⟨m / monomialTerm C.e q, hU.1⟩ : R) • monomialTerm C.e q = m := by
    rw [Subalgebra.smul_def]
    exact div_mul_cancel₀ m ht0
  rw [← hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq, h0, hu, rfl⟩)

theorem noFreeCoordOfRadicalMonomials_of_nonunitMonomialsMemRadical {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk)
    (hNonunitMonomialsMemRadical : NonunitMonomialsMemRadical vk) : NoFreeCoordOfRadicalMonomials vk := by
  intro K _ _ π R hR C hsub
  by_contra hc
  have i : Fin C.c := ⟨0, Nat.pos_of_ne_zero hc⟩
  obtain ⟨R', hRR', hloc, hyU, hmono⟩ := exists_generization_freeParameter_isUnitIn hB hG π R hR C i
  obtain ⟨-, n, hn⟩ := hsub (LogChartsNearGoodPoints.freeParameters_mem_nonunitsIn C i)
  have hS : nonunitsIn R ∩ monomials π R ⊆ nonunitsIn R' := by
    intro m hm
    obtain ⟨-, j, hj⟩ := hNonunitMonomialsMemRadical K π R hR C hm
    refine mem_nonunitsIn_of_pow_mem (hRR' hm.1.1) (span_subset_nonunitsIn hB hloc hRR' ?_ hj)
    rintro _ ⟨a, ha, h0, hu, rfl⟩
    exact hmono a ha h0 hu
  exact (span_subset_nonunitsIn hB hloc hRR' hS hn).2 (isUnitIn_pow hyU n)

end UnitFaces

theorem noFreeCoordOfRadicalMonomials_of_monomialEqUnitMulTerm {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk)
    (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk) : NoFreeCoordOfRadicalMonomials vk :=
  UnitFaces.noFreeCoordOfRadicalMonomials_of_nonunitMonomialsMemRadical vk hB hG (UnitFaces.nonunitMonomialsMemRadical_of_monomialEqUnitMulTerm vk hMonomialEqUnitMulTerm)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
