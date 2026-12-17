import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.PullbackProperties
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.OrthonormalTransfer
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {n : ℕ}

def boundedSubset : Subring (MvPowerSeries (Fin n) Ω) where
  carrier := {f | IsBounded f}
  mul_mem' := by
    rintro f g ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    refine ⟨max C₁ 0 * max C₂ 0, fun I => ?_⟩
    classical
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
    rw [norm_mul]
    exact mul_le_mul ((h₁ _).trans (le_max_left _ _)) ((h₂ _).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  one_mem' := ⟨1, fun I => by
    classical
    rw [coeff_one]; split_ifs <;> simp⟩
  add_mem' := by
    rintro f g ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    exact ⟨C₁ + C₂, fun I => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ I) (h₂ I))⟩
  zero_mem' := ⟨0, fun I => by simp⟩
  neg_mem' := by
    rintro f ⟨C, h⟩
    exact ⟨C, fun I => by rw [map_neg, norm_neg]; exact h I⟩

theorem sup_isometry (g : MvPowerSeries (Fin n) Ω) (c : ℝ) (h0 : ‖coeff 0 g‖ = c)
    (h : ∀ I, ‖coeff I g‖ ≤ c) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ⨆ I : Fin n →₀ ℕ, ‖coeff I g‖ * r ^ I.degree = c := by
  have key : ∀ I : Fin n →₀ ℕ, ‖coeff I g‖ * r ^ I.degree ≤ c := fun I =>
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans (h I)
  have hb : BddAbove (Set.range fun I : Fin n →₀ ℕ => ‖coeff I g‖ * r ^ I.degree) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨I, rfl⟩
    exact key I
  refine le_antisymm (ciSup_le key) ?_
  refine le_ciSup_of_le hb 0 ?_
  simp [← h0]

end

section
variable {Kb Ω : Type u} [NormedField Kb] [NormedField Ω] [IsUltrametricDist Ω] {n : ℕ}

noncomputable def completion (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
    (ι : Kb →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) : Kb →+* (boundedSubset : Subring (MvPowerSeries (Fin n) Ω)) :=
  RingHom.codRestrict ((MvPowerSeries.map ι).comp tay) boundedSubset fun x =>
    ⟨‖x‖, fun I => by simp only [RingHom.comp_apply, coeff_map, hι]; exact htay x I⟩

theorem coe_completion (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
    (ι : Kb →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (y : Kb) :
    (completion tay htay ι hι y : MvPowerSeries (Fin n) Ω) = MvPowerSeries.map ι (tay y) := rfl

end

section
theorem map_inv_matrix {K L : Type u} [Field K] [Field L] (f : K →+* L) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) : (M.map f)⁻¹ = M⁻¹.map f := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M hM, Matrix.map_one f (map_zero f) (map_one f)]

theorem isUnit_det_of_triangular {K : Type u} [Field K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hd : ∀ a, M a a ≠ 0) (ht : ∀ a l, a < l → M a l = 0) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M (fun i j h => ht i j h)]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => hd a)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound
