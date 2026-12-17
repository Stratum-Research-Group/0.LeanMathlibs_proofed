import Foliation.AllRanks.Global.EtaleSpreading.AdaptedNeighbourhoodExistence

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem centreQuotient_isUnit_onor (P : StrongVGPoint K F X π) :
    ∃ a : Fin P.numEquations → ℕ, (∀ i, 0 < a i) ∧
      ((P.fπ : E) / ∏ i, P.roots i ^ a i) ∈ kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree ∧
      ((P.fπ : E) / ∏ i, P.roots i ^ a i)⁻¹ ∈ kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree := by
  obtain ⟨a, ha, hv3⟩ := P.isStronglyVeryGood_roots.2
  have hprod : (∏ i, P.roots i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (vgPoint_root_ne_zero P i))
  have hg : ∀ M : Ideal (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree), M.IsMaximal →
      ((P.fπ : E) / ∏ i, P.roots i ^ a i) ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree) M ∧
      ((P.fπ : E) / ∏ i, P.roots i ^ a i)⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree) M := by
    intro M hM
    obtain ⟨w, hw, hwi, hfw⟩ := hv3 M hM
    have he : (P.fπ : E) / ∏ i, P.roots i ^ a i = w := by
      rw [hfw, mul_div_assoc, div_self hprod, mul_one]
    rw [he]; exact ⟨hw, hwi⟩
  exact ⟨a, ha, mem_of_forall_maximal_mem_localizationAt _ _ (fun M hM => (hg M hM).1), mem_of_forall_maximal_mem_localizationAt _ _ (fun M hM => (hg M hM).2)⟩

end Foliation.AllRanks.Global.EtaleSpreading
