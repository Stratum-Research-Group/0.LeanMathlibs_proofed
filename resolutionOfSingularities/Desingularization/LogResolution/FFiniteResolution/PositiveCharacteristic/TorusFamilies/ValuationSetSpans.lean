import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InverseUnitImageAdjunction
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_adjoinInvUnitImages (hB : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'}
    (hR₀ : R₀ ∈ spec D) (hDE : ∀ d ∈ D, i d ∈ E) {r : K} (hr : r ∈ R₀) : i r ∈ adjoinInvUnitImages i D R₀ E := by
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := ((hB.spec_iff.mp hR₀).2).2 r hr
  rw [map_div₀, div_eq_mul_inv]
  exact mul_mem (le_adjoinInvUnitImages i D R₀ E (hDE a ha)) (inv_map_mem_adjoinInvUnitImages i E hb hu)

theorem setOf_forall_mem_valuation_eq_spanIn (hB : SubalgebraSpecProperties k) (hIc : IntegralClosureProperties k) (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'}
    {I : Set K'} (P : Subalgebra k K' → Set K') (W : Set (Subalgebra k K')) (S : Set K)
    (hR₀ : R₀ ∈ spec D) (hDE : ∀ d ∈ D, i d ∈ E) (hEc : ∀ y, i y ∈ E → y ∈ D) (hEn : IsNormal E)
    (hIE : I ⊆ E) (hW : ∀ O, O ∈ W ↔ IsValuationSubalgebra O ∧ adjoinInvUnitImages i D R₀ E ≤ O)
    (hP : ∀ O, IsValuationSubalgebra O → E ≤ O → P O = spanIn O I)
    (hS : spanIn D S = {d | d ∈ D ∧ i d ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal E I}) :
    {h | h ∈ R₀ ∧ ∀ O ∈ W, i h ∈ P O} = spanIn R₀ S := by
  have hDR : D ≤ R₀ := ((hB.spec_iff.mp hR₀).2).1
  have hPW : ∀ O ∈ W, P O = spanIn O I := fun O hO =>
    hP O ((hW O).1 hO).1 ((le_adjoinInvUnitImages i D R₀ E).trans ((hW O).1 hO).2)
  apply Set.Subset.antisymm
  · rintro h ⟨hh, hO⟩
    have h1 : i h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (adjoinInvUnitImages i D R₀ E) I := by
      rw [hIc.val]
      intro O hv hle
      have hOW : O ∈ W := (hW O).2 ⟨hv, hle⟩
      rw [← hPW O hOW]; exact hO O hOW
    rw [hIc.loc (isLocalizationOf_adjoinInvUnitImages i hDE)] at h1
    obtain ⟨t, ht, hu, hth⟩ := exists_isUnitIn_mul_mem_of_mem_spanIn i hDE (hIc.span.1) h1
    have hE : i (t * h) ∈ E := by
      rw [map_mul]; exact (hIc.sub hEn hIE hth).1
    have hd : t * h ∈ D := hEc _ hE
    have hJ : t * h ∈ spanIn D S := by rw [hS]; exact ⟨hd, by rw [map_mul]; exact hth⟩
    have hJ' : t * h ∈ spanIn R₀ S := spanIn_subset_of_le hDR hJ
    have e : h = t⁻¹ * (t * h) := by field_simp [hu.2.1]
    rw [e]; exact mul_mem_spanIn hu.2.2 hJ'
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem s hs =>
      have hs' : s ∈ spanIn D S := subset_spanIn D S hs
      rw [hS] at hs'
      refine ⟨hDR hs'.1, fun O hO => ?_⟩
      rw [hPW O hO]
      exact hIc.val.1 hs'.2 O ((hW O).1 hO).1 ((le_adjoinInvUnitImages i D R₀ E).trans ((hW O).1 hO).2)
    | zero => exact ⟨zero_mem _, fun O hO => by rw [hPW O hO, map_zero]; exact zero_mem_spanIn⟩
    | add y z _ _ hy hz =>
      exact ⟨add_mem hy.1 hz.1, fun O hO => by
        rw [hPW O hO, map_add]
        exact add_mem_spanIn (by rw [← hPW O hO]; exact hy.2 O hO) (by rw [← hPW O hO]; exact hz.2 O hO)⟩
    | smul r y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem r.2 hy.1, fun O hO => ?_⟩
      rw [hPW O hO, map_mul]
      refine mul_mem_spanIn (((hW O).1 hO).2 (map_mem_adjoinInvUnitImages hB i hR₀ hDE r.2)) ?_
      rw [← hPW O hO]; exact hy.2 O hO

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
