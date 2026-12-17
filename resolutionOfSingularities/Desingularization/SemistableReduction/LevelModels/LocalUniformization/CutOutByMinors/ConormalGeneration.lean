import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ResidueCoeffMatrix
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

namespace MinorProductIsStable
variable {k K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K']

theorem span_mulInvSpan_eq {S T : Subalgebra vk.integer K'} (hST : S ≤ T) (Δ : Set K') :
    span T (mulInvSpan S Δ) = span T {x | ∃ δ ∈ Δ, ∃ z : K', (∀ δ' ∈ Δ, z * δ' ∈ S) ∧ x = z * δ} := by
  unfold span mulInvSpan span
  congr 1
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_mono Submodule.subset_span)
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x x' _ _ hx hx' => exact Submodule.add_mem _ hx hx'
  | smul a x _ hx =>
    exact Submodule.smul_mem _ (⟨a, hST a.2⟩ : T) hx

end MinorProductIsStable

theorem generatesConormalOfPrincipalMinors_of_discretelyValued {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) : GeneratesConormalOfPrincipalMinors vk := by
  classical
  intro K K' _ _ _ _ ξ ρ c y I S T g _ hres hmin hI hT hST hg0 hspan
  rw [MinorProductIsStable.span_mulInvSpan_eq hST] at hspan
  obtain ⟨t, ⟨δ₀, hδ₀, z₀, hz₀, rfl⟩, ht0, htspan⟩ := hB.gen_of_princ hT hg0 hspan
  have hz0 : z₀ ≠ 0 := left_ne_zero_of_mul ht0
  have hd0 : δ₀ ≠ 0 := right_ne_zero_of_mul ht0
  have hquot : ∀ δ' ∈ conormalMinors ρ y I, δ' / δ₀ ∈ T := by
    intro δ' hδ'
    have hm : z₀ * δ' ∈ span T {z₀ * δ₀} := by
      rw [← htspan]; exact Submodule.subset_span ⟨δ', hδ', z₀, hz₀, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
    have : δ' = (r : K') * δ₀ := by
      apply mul_left_cancel₀ hz0
      rw [← hr, Subalgebra.smul_def]; ring
    rw [this, mul_div_cancel_right₀ _ hd0]; exact r.2
  obtain ⟨f, a, hf, rfl⟩ := hδ₀
  choose g hgf hga using fun i => (hf i).2
  refine ⟨f, fun i => (hf i).1, fun h hh => ?_⟩
  obtain ⟨G, hG⟩ := MinorProductIsStable.exists_eq_sum_mul_of_mem_nonunitsIn hmin.1 (hI hh)
  set b : Fin c → K' := fun l => ρ (G l) with hbdef
  set A := Matrix.of a with hA
  have hminor : ∀ i, (A.updateRow i b).det / A.det ∈ T := fun i =>
    hquot _ ⟨Function.update f i h, Function.update a i b, fun j => by
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        exact ⟨hh, G, hG, fun l => rfl⟩
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact hf j, rfl⟩
  set r : Fin c → K' := fun i => (A.updateRow i b).det / A.det with hr
  have hb : ∀ l, b l = ∑ i, r i * a i l := by
    intro l
    have hcr := congrFun (Matrix.mulVec_cramer A.transpose b) l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply,
      Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at hcr
    simp only [hr, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [eq_div_iff hd0]
    rw [mul_comm, ← hcr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA, Matrix.of_apply, mul_comm]
  choose α hα using fun i => hres.1 (r i)
  refine ⟨α, fun i => (hα i).symm ▸ hminor i, ?_⟩
  set cl : Fin c → ξ := fun l => G l - ∑ i, α i * g i l with hcl
  have hcN : ∀ l, (cl l : K) ∈ nonunitsIn ξ := fun l => ⟨(cl l).2, (hres.2 (cl l)).1 (by
    simp only [hcl, map_sub, map_sum, map_mul, hα, ← hga]
    rw [sub_eq_zero]; exact hb l)⟩
  have heq : h - ∑ i, (α i : K) * f i = ∑ l, (cl l : K) * y l := by
    rw [hG]
    simp_rw [hgf]
    simp only [hcl, Subalgebra.coe_sub, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun l _ => Submodule.mul_mem_mul (Submodule.subset_span (hcN l))
    (Submodule.subset_span (MinorProductIsStable.mem_nonunitsIn_of_span_eq hmin.1 l))

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
