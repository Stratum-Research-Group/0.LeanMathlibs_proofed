import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.MonomialComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] {j j' : ℕ} {i : K →ₐ[k] K'} {G : TorusGrading vk K j} {G' : TorusGrading vk K' j'}
  {σ : Fin j' ≃ Fin j ⊕ ι} {v : ι → K'}

theorem exists_eq_div_monomialSubring (hv0 : ∀ a, v a ≠ 0) (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (y : K') : ∃ P ∈ iSupShiftedComponents i G σ v, ∃ Q ∈ iSupShiftedComponents i G σ v, Q ≠ 0 ∧ y = P / Q := by
  let Fr : IntermediateField k K' :=
    { carrier := {x | ∃ P ∈ iSupShiftedComponents i G σ v, ∃ Q ∈ iSupShiftedComponents i G σ v, Q ≠ 0 ∧ x = P / Q}
      mul_mem' := by
        rintro _ _ ⟨P, hP, Q, hQ, hQ0, rfl⟩ ⟨P', hP', Q', hQ', hQ0', rfl⟩
        exact ⟨P * P', mul_mem_monomialSubring hv0 hP hP', Q * Q', mul_mem_monomialSubring hv0 hQ hQ', mul_ne_zero hQ0 hQ0',
          by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, one_mem_monomialSubring, 1, one_mem_monomialSubring, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨P, hP, Q, hQ, hQ0, rfl⟩ ⟨P', hP', Q', hQ', hQ0', rfl⟩
        exact ⟨P * Q' + Q * P', add_mem (mul_mem_monomialSubring hv0 hP hQ') (mul_mem_monomialSubring hv0 hQ hP'), Q * Q',
          mul_mem_monomialSubring hv0 hQ hQ', mul_ne_zero hQ0 hQ0', by rw [div_add_div _ _ hQ0 hQ0']⟩
      zero_mem' := ⟨0, zero_mem _, 1, one_mem_monomialSubring, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨algebraMap k K' c, by
          rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c one_mem_monomialSubring,
        1, one_mem_monomialSubring, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨P, hP, Q, hQ, hQ0, rfl⟩
        by_cases hP0 : P = 0
        · exact ⟨0, zero_mem _, 1, one_mem_monomialSubring, one_ne_zero, by simp [hP0]⟩
        · exact ⟨Q, hQ, P, hP, hP0, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ Fr := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
      exact ⟨i a, apply_mem_monomialSubring ha, i b, apply_mem_monomialSubring hb, (map_ne_zero i).2 hb0, by rw [map_div₀]⟩
    · exact ⟨v a, variable_mem_monomialSubring a, 1, one_mem_monomialSubring, one_ne_zero, (div_one _).symm⟩
  rw [hgen] at hle
  exact hle (IntermediateField.mem_top : y ∈ (⊤ : IntermediateField k K'))

theorem exists_mem_component_eq_mul_variableMonomial (hv0 : ∀ a, v a ≠ 0) (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    (m : Fin j' → ℤ) (y : K') (hy : y ∈ G'.pc m) : ∃ f ∈ G.pc (baseExponents σ m), y = i f * variableMonomial σ v m := by
  classical
  obtain ⟨P, hP, Q, hQ, hQ0, rfl⟩ := exists_eq_div_monomialSubring (vk := vk) (G := G) (σ := σ) hv0 hgen y
  obtain ⟨sq, q, hq, hq0, rfl⟩ := exists_finset_sum_eq_of_mem_iSup (monomialShiftedComponent i G σ v) hQ
  obtain ⟨sp, p, hp, hp0, rfl⟩ := exists_finset_sum_eq_of_mem_iSup (monomialShiftedComponent i G σ v) hP
  obtain ⟨n₀, hn₀, hqn₀⟩ : ∃ n ∈ sq, q n ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact hQ0 (Finset.sum_eq_zero hc)
  set yy := (∑ n ∈ sp, p n) / ∑ n ∈ sq, q n with hyy
  have hyQ : yy * ∑ n ∈ sq, q n = ∑ n ∈ sp, p n := div_mul_cancel₀ _ hQ0
  set U := sq.image (· + m) ∪ sp with hU
  have ha : ∀ w, yy * q (w - m) ∈ G'.pc w := by
    intro w
    have := G'.mul m (w - m) _ _ hy (monomialComponent_le_component hwt _ (hq (w - m)))
    have e : m + (w - m) = w := by abel
    rwa [e] at this
  have hs : ∑ w ∈ U, yy * q (w - m) = ∑ w ∈ U, p w := by
    have e1 : ∑ w ∈ U, yy * q (w - m) = ∑ w ∈ sq.image (· + m), yy * q (w - m) := by
      refine (Finset.sum_subset Finset.subset_union_left fun w _ hw => ?_).symm
      have : w - m ∉ sq := fun h => hw (Finset.mem_image.2 ⟨w - m, h, by abel⟩)
      rw [hq0 _ this, mul_zero]
    have e2 : ∑ w ∈ U, p w = ∑ w ∈ sp, p w :=
      (Finset.sum_subset Finset.subset_union_right fun w _ hw => hp0 w hw).symm
    rw [e1, e2, Finset.sum_image (fun a _ b _ h => add_right_cancel h), ← hyQ, Finset.mul_sum]
    simp
  have h1 := eq_of_sum_eq_of_mem_component G' U _ p ha (fun w => monomialComponent_le_component hwt _ (hp w)) hs (n₀ + m)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn₀))
  simp only [add_sub_cancel_right] at h1
  obtain ⟨f₀, hf₀, hq₀⟩ := mem_monomialComponent_iff.1 (hq n₀)
  obtain ⟨f₁, hf₁, hp₁⟩ := mem_monomialComponent_iff.1 (hp (n₀ + m))
  have hf₀0 : f₀ ≠ 0 := by
    rintro rfl
    apply hqn₀
    rw [hq₀]
    simp
  have hP0 : variableMonomial σ v n₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hv0 a)
  refine ⟨f₁ * f₀⁻¹, ?_, ?_⟩
  · have := G.mul _ _ _ _ hf₁ (G.inv _ _ hf₀)
    convert this using 2
    funext x
    simp only [baseExponents, Pi.add_apply, Pi.neg_apply]
    ring
  · have hyy' : yy = p (n₀ + m) / q n₀ := eq_div_of_mul_eq hqn₀ h1
    rw [hyy', hq₀, hp₁, monomialProduct_add hv0, map_mul, map_inv₀]
    have hi0 : i f₀ ≠ 0 := (map_ne_zero i).2 hf₀0
    field_simp
end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
