import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.AffineChange
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem derivative_at_zero {l : IntermediateField k Ω} (S : MonomialChart w l) (d : S.Index → Derivation k l Ω) (hDual : S.IsDual d)
    (i : S.Index) (hx0 : S.x0 ∈ l) (hx : ∀ j, S.x j ∈ l) :
    d i ⟨S.x0, hx0⟩ = -(Sum.elim (fun _ => S.x0) (fun _ => (0 : Ω)) i) := by
  classical
  let xl : Fin S.r → l := fun j => ⟨S.x j, hx j⟩
  have hpl : (⟨S.x0, hx0⟩ : l) * ∏ j, xl j = algebraMap k l S.π := Subtype.ext (by
    push_cast [xl]; exact S.prod_eq)
  have hD : d i ((⟨S.x0, hx0⟩ : l) * ∏ j, xl j) = 0 := by rw [hpl, Derivation.map_algebraMap]
  have hxj : ∀ j, d i (xl j) = if i = Sum.inl j then S.x j else 0 := fun j => by
    rw [hDual i (Sum.inl j) (xl j) rfl]; rfl
  have hne : ∀ j, S.x j ≠ 0 := fun j => S.valIndep.1 j
  rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply,
    IntermediateField.algebraMap_apply] at hD
  rcases i with i0 | i0
  · have hsplit : ∏ j, xl j = xl i0 * ∏ j ∈ Finset.univ.erase i0, xl j :=
      (Finset.mul_prod_erase Finset.univ xl (Finset.mem_univ i0)).symm
    have hrest : d (Sum.inl i0) (∏ j ∈ Finset.univ.erase i0, xl j) = 0 := derivative_prod _ _ _ fun j hj => by
      rw [hxj, if_neg]; intro h; exact (Finset.ne_of_mem_erase hj) (Sum.inl_injective h).symm
    rw [hsplit, Derivation.leibniz, hrest, hxj, if_pos rfl, Algebra.smul_def, Algebra.smul_def,
      IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply] at hD
    have hr0 : (∏ j ∈ Finset.univ.erase i0, ((xl j : l) : Ω)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => hne j
    have hxi : ((xl i0 : l) : Ω) = S.x i0 := rfl
    push_cast at hD
    rw [hxi] at hD
    have : (S.x i0 * (∏ j ∈ Finset.univ.erase i0, ((xl j : l) : Ω))) * (d (Sum.inl i0) ⟨S.x0, hx0⟩ + S.x0) = 0 := by
      linear_combination hD
    have h2 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (hne i0) hr0)
    simp only [Sum.elim_inl]; linear_combination h2
  · have hall : d (Sum.inr i0) (∏ j, xl j) = 0 := derivative_prod _ _ _ fun j _ => by
      rw [hxj, if_neg]; exact Sum.inr_ne_inl
    rw [hall, mul_zero, zero_add] at hD
    have hp0 : ((∏ j, xl j : l) : Ω) ≠ 0 := by
      push_cast [xl]; exact Finset.prod_ne_zero_iff.2 fun j _ => hne j
    simp only [Sum.elim_inr, neg_zero]
    exact (mul_eq_zero.1 hD).resolve_left hp0

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
