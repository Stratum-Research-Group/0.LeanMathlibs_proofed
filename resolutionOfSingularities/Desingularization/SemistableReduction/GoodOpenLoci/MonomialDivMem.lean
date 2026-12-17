import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LocalMonomialization
namespace MonomialChart
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} (C : MonomialChart w K)

theorem div_mem_localRing_of_isMonomial {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g) (hw : w f = w g) : f / g ∈ C.R := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  obtain ⟨e', he', he1', a', rfl⟩ := hg
  have hx : ∀ i, w (C.x i) ≠ 0 := fun i => by simpa using C.monomialCoordinates_ne_zero i
  have hw' : ∏ i, w (C.x i) ^ a i = ∏ i, w (C.x i) ^ a' i := by
    simpa [map_mul, he1, he1', map_prod, map_zpow₀] using hw
  have hne : ∏ i, w (C.x i) ^ a' i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  have haa : a - a' = 0 := C.valIndep.2 (a - a') (by
    simp only [Pi.sub_apply, zpow_sub₀ (hx _), Finset.prod_div_distrib, hw', div_self hne])
  have ha : a = a' := sub_eq_zero.1 haa
  subst ha
  have hP : ∏ i, C.x i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.monomialCoordinates_ne_zero i)
  rw [mul_div_mul_right _ _ hP, div_eq_mul_inv]
  exact mul_mem he (C.inv_mem he' he1')

end MonomialChart
end Desingularization.SemistableReduction.LocalMonomialization
