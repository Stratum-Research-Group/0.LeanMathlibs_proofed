import Mathlib
import ResolutionCharZero.ForMathlib.RegularLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

theorem linearIndependent_cotangent_of_regularParams {R : Type*} [CommRing R] [IsRegularLocalRing R] {ι : Type*} [Fintype ι]
    (y : ι → R) (hspan : Ideal.span (Set.range y) = IsLocalRing.maximalIdeal R)
    (hdim : ringKrullDim R = (Fintype.card ι : WithBot ℕ∞)) (hy : ∀ l, y l ∈ IsLocalRing.maximalIdeal R) :
    LinearIndependent (IsLocalRing.ResidueField R)
      (fun l => (IsLocalRing.maximalIdeal R).toCotangent ⟨y l, hy l⟩ : ι → IsLocalRing.CotangentSpace R) := by
  classical
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rintro v -
    obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.toCotangent_surjective _ v
    have hz2 : z ∈ Ideal.span (Set.range y) := by rw [hspan]; exact hz
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hz2
    have e : (⟨z, hz⟩ : IsLocalRing.maximalIdeal R) =
        ∑ l, c l • (⟨y l, hy l⟩ : IsLocalRing.maximalIdeal R) := by
      apply Subtype.ext
      show z = _
      rw [Submodule.coe_sum, ← hc]
      rfl
    have e2 : (IsLocalRing.maximalIdeal R).toCotangent ⟨z, hz⟩ =
        ∑ l, algebraMap R (IsLocalRing.ResidueField R) (c l) •
          (IsLocalRing.maximalIdeal R).toCotangent ⟨y l, hy l⟩ := by
      rw [e, map_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [map_smul, algebraMap_smul]
    rw [e2]
    exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  · have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
    rw [hdim] at h
    exact_mod_cast h.symm

theorem regularParam_not_dvd_unit_mul_monomial {R : Type*} [CommRing R] [IsRegularLocalRing R] {ι : Type*} [Fintype ι]
    (y : ι → R) (hspan : Ideal.span (Set.range y) = IsLocalRing.maximalIdeal R)
    (hdim : ringKrullDim R = (Fintype.card ι : WithBot ℕ∞)) (i : ι) (e : ι → ℕ) (he : e i = 0) (u : R)
    (hu : IsUnit u) : ¬ y i ∣ u * ∏ l, y l ^ e l := by
  classical
  have hy : ∀ l, y l ∈ IsLocalRing.maximalIdeal R := fun l => hspan ▸ Ideal.subset_span ⟨l, rfl⟩
  have hli := linearIndependent_cotangent_of_regularParams y hspan hdim hy
  have hP := IsRegularLocalRing.isPrime_span_singleton y hy hli i
  intro hd
  have hmem : u * ∏ l, y l ^ e l ∈ Ideal.span ({y i} : Set R) := Ideal.mem_span_singleton.2 hd
  rcases hP.mem_or_mem hmem with h | h
  · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  · obtain ⟨l, -, hl⟩ := (hP.prod_mem_iff).1 h
    by_cases hli' : l = i
    · subst hli'; rw [he, pow_zero] at hl; exact hP.ne_top ((Ideal.eq_top_iff_one _).2 hl)
    · exact IsRegularLocalRing.notMem_span_singleton y hy hli (Ne.symm hli') (hP.mem_of_pow_mem _ hl)

end Foliation.Curves.LocalToGlobal
