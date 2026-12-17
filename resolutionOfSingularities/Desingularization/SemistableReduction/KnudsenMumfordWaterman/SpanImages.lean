import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteConeMembership
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntegerSpan

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem mem_ratSpan_of_mem_finiteCone_of_finset {r : ℕ} {S : Finset (RatVec r)} {x : RatVec r} (hx : x ∈ finiteCone S) : x ∈ ratSpan S := by
  obtain ⟨a, -, rfl⟩ := hx
  exact Submodule.sum_mem _ (fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv))

variable {r r' : ℕ} (f : RatVec r →ₗ[ℚ] RatVec r') (hf : Function.Injective f) (S : Finset (RatVec r))
include hf

theorem exists_mem_halfOpenBox_of_mem_image {x : RatVec r'} (hx : x ∈ halfOpenBox (S.image f)) : ∃ y ∈ halfOpenBox S, f y = x := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨_, ⟨fun v => a (f v), fun v => ha _, rfl⟩, (sum_image_smul_eq_map_sum f hf S a).symm⟩

theorem exists_mem_finiteCone_of_mem_image {x : RatVec r'} (hx : x ∈ finiteCone (S.image f)) : ∃ y ∈ finiteCone S, f y = x := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨_, ⟨fun v => a (f v), fun v => ha _, rfl⟩, (sum_image_smul_eq_map_sum f hf S a).symm⟩

theorem exists_mem_intSpan_of_mem_image {x : RatVec r'} (hx : x ∈ intSpan (S.image f)) : ∃ y ∈ intSpan S, f y = x := by
  obtain ⟨k, rfl⟩ := exists_int_coeffs_sum_eq_of_mem_intSpan hx
  exact ⟨_, sum_smul_mem_intSpan S (fun v => (k (f v) : ℚ)) (fun v _ => ⟨k (f v), rfl⟩),
    (sum_image_smul_eq_map_sum f hf S (fun u => (k u : ℚ))).symm⟩

theorem sum_image_invFun_smul_eq_map_sum (a : RatVec r → ℚ) :
    ∑ u ∈ S.image f, a (Function.invFun f u) • u = f (∑ v ∈ S, a v • v) := by
  rw [sum_image_smul_eq_map_sum f hf]
  congr 1
  exact Finset.sum_congr rfl (fun v _ => by rw [Function.leftInverse_invFun hf v])

theorem map_mem_halfOpenBox_image {x : RatVec r} (hx : x ∈ halfOpenBox S) : f x ∈ halfOpenBox (S.image f) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨fun u => a (Function.invFun f u), fun u => ha _, (sum_image_invFun_smul_eq_map_sum f hf S a).symm⟩

theorem map_mem_finiteCone_image {x : RatVec r} (hx : x ∈ finiteCone S) : f x ∈ finiteCone (S.image f) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨fun u => a (Function.invFun f u), fun u => ha _, (sum_image_invFun_smul_eq_map_sum f hf S a).symm⟩

theorem map_mem_intSpan_image {x : RatVec r} (hx : x ∈ intSpan S) : f x ∈ intSpan (S.image f) := by
  obtain ⟨k, rfl⟩ := exists_int_coeffs_sum_eq_of_mem_intSpan hx
  rw [← sum_image_invFun_smul_eq_map_sum f hf S (fun v => (k v : ℚ))]
  exact sum_smul_mem_intSpan _ _ (fun u _ => ⟨k (Function.invFun f u), rfl⟩)

omit hf in
theorem mem_finiteCone_filter_faceCone {n : ℕ} {r : Fin n → ℕ} {X : RationalConeComplex n r} (hX : X.IsAdmissible) {j i : Fin n} (hji : X.le j i)
    {ω : Finset (RatVec (r i))} (hω : ∀ v ∈ ω, v ∈ X.cellCone i) {x : RatVec (r i)} (hx : x ∈ finiteCone ω)
    (hxσ : x ∈ X.cellCone i) (hxf : x ∈ X.faceCone j i) [DecidablePred (fun v => v ∈ X.faceCone j i)] :
    x ∈ finiteCone (ω.filter (fun v => v ∈ X.faceCone j i)) := by
  obtain ⟨u, hu0, hu⟩ := hX.fn j i hji
  obtain ⟨c, hc, rfl⟩ := hx
  have hux : u (∑ v ∈ ω, c v • v) = 0 := (hu _ hxσ).2 hxf
  rw [map_sum] at hux
  simp only [map_smul, smul_eq_mul] at hux
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv => mul_nonneg (hc v) (hu0 v (hω v hv)))).1 hux
  refine ⟨c, hc, ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  split_ifs with h
  · rfl
  · have h1 : u v ≠ 0 := fun h0 => h ((hu v (hω v hv)).1 h0)
    have h2 : c v = 0 := by
      rcases mul_eq_zero.1 (hz v hv) with h3 | h3
      · exact h3
      · exact absurd h3 h1
    rw [h2, zero_smul]

end Desingularization.SemistableReduction.RationalConeComplexes
