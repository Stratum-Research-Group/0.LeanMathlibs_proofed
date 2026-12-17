import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.ValuationCenter
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField k Ω} (C : MonomialChart w K)

structure RefinementData where
  γ₀ : k
  γ : Fin C.r → k
  x0' : Ω
  x' : Fin C.r → Ω
  h0 : γ₀ ≠ 0
  hγ : ∀ i, γ i ≠ 0
  hle0 : w (algebraMap k Ω γ₀) ≤ 1
  hle : ∀ i, w (algebraMap k Ω (γ i)) ≤ 1
  heq0 : C.x0 = algebraMap k Ω γ₀ * x0'
  heq : ∀ i, C.x i = algebraMap k Ω (γ i) * x' i
  hlt0 : w x0' < 1
  hlt : ∀ i, w (x' i) < 1

namespace RefinementData
variable {C} (D : RefinementData C)

noncomputable def refinedCoordinateRing : Subalgebra (valuationRing k w) Ω := C.aff.choose ⊔ Algebra.adjoin (valuationRing k w) (insert D.x0' (Set.range D.x'))

theorem bound_le : C.aff.choose ≤ D.refinedCoordinateRing := le_sup_left

theorem chart_distinguishedCoord_mem : D.x0' ∈ D.refinedCoordinateRing := (le_sup_right : _ ≤ D.refinedCoordinateRing) (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem chart_coord_mem (i : Fin C.r) : D.x' i ∈ D.refinedCoordinateRing :=
  (le_sup_right : _ ≤ D.refinedCoordinateRing) (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self i)))

theorem subring_le : C.R ≤ center w D.refinedCoordinateRing := (subring_eq C).le.trans (center_mono D.bound_le)

theorem chart_bound_le_one : ∀ f ∈ D.refinedCoordinateRing, w f ≤ 1 := fun f hf =>
  (sup_le (c := valueSubgroup w) (fun g hg => C.aff.choose_spec.1.2.1 g hg)
    (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨D.hlt0.le, Set.range_subset_iff.2 fun j => (D.hlt j).le⟩))) hf

theorem coord_ne_zero : algebraMap k Ω D.γ₀ ≠ 0 := (map_ne_zero _).2 D.h0
theorem coord_ne (i : Fin C.r) : algebraMap k Ω (D.γ i) ≠ 0 := (map_ne_zero _).2 (D.hγ i)

theorem chart_distinguishedCoord_eq : D.x0' = C.x0 / algebraMap k Ω D.γ₀ := by
  rw [eq_div_iff D.coord_ne_zero, D.heq0, mul_comm]

theorem chart_coord_eq (i : Fin C.r) : D.x' i = C.x i / algebraMap k Ω (D.γ i) := by
  rw [eq_div_iff (D.coord_ne i), D.heq i, mul_comm]

theorem chart_bound_le_fieldBound : ∀ f ∈ D.refinedCoordinateRing, f ∈ K := fun f hf =>
  (sup_le (c := residueSubfield w K) (fun g hg => bound_le_fieldBound C g hg) (Algebra.adjoin_le (Set.insert_subset_iff.2
    ⟨by rw [D.chart_distinguishedCoord_eq]; exact K.div_mem (subring_le_valuationSubring C _ C.x0_mem.1) (K.algebraMap_mem _),
     Set.range_subset_iff.2 fun j => by
      rw [D.chart_coord_eq j]; exact K.div_mem (subring_le_valuationSubring C _ (C.x_mem j).1) (K.algebraMap_mem _)⟩))) hf

theorem isAffine : IsAffine w K D.refinedCoordinateRing := by
  classical
  refine ⟨C.aff.choose_spec.1.1.sup ⟨insert D.x0' (Finset.univ.image D.x'), ?_⟩, D.chart_bound_le_one, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · obtain ⟨g, hg, h, hh, e⟩ := (C.aff.choose_spec.1.2.2 f).1 hf
    exact ⟨g, D.bound_le hg, h, D.bound_le hh, e⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact K.div_mem (D.chart_bound_le_fieldBound g hg) (D.chart_bound_le_fieldBound h hh)

theorem exists_decomposition {g : Ω} (hg : g ∈ D.refinedCoordinateRing) : ∃ g0 ∈ C.aff.choose, ∃ a0 ∈ D.refinedCoordinateRing, ∃ a : Fin C.r → Ω,
    (∀ i, a i ∈ D.refinedCoordinateRing) ∧ g = g0 + a0 * D.x0' + ∑ i, a i * D.x' i := by
  classical
  let S : Subalgebra (valuationRing k w) Ω :=
    { carrier := {g | g ∈ D.refinedCoordinateRing ∧ ∃ g0 ∈ C.aff.choose, ∃ a0 ∈ D.refinedCoordinateRing, ∃ a : Fin C.r → Ω,
        (∀ i, a i ∈ D.refinedCoordinateRing) ∧ g = g0 + a0 * D.x0' + ∑ i, a i * D.x' i}
      mul_mem' := by
        rintro g h ⟨hgB, g0, hg0, a0, ha0, a, ha, hgE⟩ ⟨hhB, _root_.Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData.h0, hh0, b0, hb0, b, hb, hhE⟩
        refine ⟨mul_mem hgB hhB, g0 * _root_.Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData.h0, mul_mem hg0 hh0, g0 * b0 + a0 * h,
          add_mem (mul_mem (D.bound_le hg0) hb0) (mul_mem ha0 hhB), fun i => g0 * b i + a i * h,
          fun i => add_mem (mul_mem (D.bound_le hg0) (hb i)) (mul_mem (ha i) hhB), ?_⟩
        have hs : ∑ i, (g0 * b i + a i * h) * D.x' i =
            g0 * ∑ i, b i * D.x' i + h * ∑ i, a i * D.x' i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hs]; linear_combination h * hgE + g0 * hhE
      add_mem' := by
        rintro g h ⟨hgB, g0, hg0, a0, ha0, a, ha, hgE⟩ ⟨hhB, _root_.Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData.h0, hh0, b0, hb0, b, hb, hhE⟩
        refine ⟨add_mem hgB hhB, g0 + _root_.Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement.RefinementData.h0, add_mem hg0 hh0, a0 + b0, add_mem ha0 hb0,
          fun i => a i + b i, fun i => add_mem (ha i) (hb i), ?_⟩
        have hs : ∑ i, (a i + b i) * D.x' i = ∑ i, a i * D.x' i + ∑ i, b i * D.x' i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
        rw [hs]; linear_combination hgE + hhE
      algebraMap_mem' := fun c => ⟨D.refinedCoordinateRing.algebraMap_mem c, algebraMap _ Ω c,
        C.aff.choose.algebraMap_mem c, 0, zero_mem _, 0, fun _ => zero_mem _, by simp⟩ }
  have hle : D.refinedCoordinateRing ≤ S := sup_le (fun b hb => ⟨D.bound_le hb, b, hb, 0, zero_mem _, 0, fun _ => zero_mem _, by simp⟩)
    (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨⟨D.chart_distinguishedCoord_mem, 0, zero_mem _, 1, one_mem _, 0,
      fun _ => zero_mem _, by simp⟩, Set.range_subset_iff.2 fun j => ⟨D.chart_coord_mem j, 0, zero_mem _, 0, zero_mem _,
      fun i => if i = j then 1 else 0, fun i => by beta_reduce; split_ifs; exacts [one_mem _, zero_mem _], by simp⟩⟩))
  obtain ⟨-, h⟩ := hle hg
  exact h

theorem valuation_combination_lt_one {a0 : Ω} (ha0 : a0 ∈ D.refinedCoordinateRing) {a : Fin C.r → Ω} (ha : ∀ i, a i ∈ D.refinedCoordinateRing) :
    w (a0 * D.x0' + ∑ i, a i * D.x' i) < 1 := by
  refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (D.chart_bound_le_one _ ha0)).trans_lt D.hlt0
  · exact w.map_sum_lt one_ne_zero fun i _ => by
      rw [map_mul]; exact (mul_le_of_le_one_left zero_le (D.chart_bound_le_one _ (ha i))).trans_lt (D.hlt i)

end RefinementData
end Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement
