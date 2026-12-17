import Mathlib
import ResolutionCharZero.ForMathlib.RegularLocalRing

universe u

namespace Foliation.Curves.Local.Uniformization

theorem linearIndependent_toCotangent_of_regularParameters {R : Type*} [CommRing R] [IsRegularLocalRing R] {ι : Type*} [Fintype ι]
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

end Foliation.Curves.Local.Uniformization
