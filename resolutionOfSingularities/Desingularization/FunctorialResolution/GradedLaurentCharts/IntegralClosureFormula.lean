import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.Masks
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.Integrality
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.IntegralClosureFormula
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZero_integralClosure_blowup_eq_masked : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotientFormulaGeneral.{u} := by
  intro k K _ _ _ r R τ hR hτ hτR m c wt hc hgR
  classical
  let P : Fin r → Prop := fun D => AddMonoidAlgebra.single (2 • Pi.single D (1 : ℤ)) (τ D) ∈ R ∧
      AddMonoidAlgebra.single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ ∈ R
  have hPR : ∀ D, P D → AddMonoidAlgebra.single (2 • Pi.single D (1 : ℤ)) (τ D) ∈ R ∧
      AddMonoidAlgebra.single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ ∈ R := fun D h => h
  have hnP : ∀ D, ¬ P D → ∀ f ∈ R, ∀ n ∈ (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, n D = 0 :=
    fun D h => (hτR D).resolve_left h
  have hwt : ∀ i D, ¬ P D → wt i D = 0 := by
    intro i D hD
    refine hnP D hD _ (hgR i) (wt i) ?_
    rw [coeff_single]
    exact Finsupp.mem_support_iff.2 (by simp [hc i])
  have hwtd : ∀ i, ∀ D, ¬ P D → (wt i - wt 0) D = 0 := by
    intro i D hD
    rw [Pi.sub_apply, hwt i D hD, hwt 0 D hD, sub_zero]
  set t : (Fin r → ℤ) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := fun n => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask P n) with htdef
  have ht : ∀ a b, t (a + b) = t a * t b := by
    intro a b
    simp only [htdef, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_add hτ]
  have ht0 : t 0 = 1 := by simp only [htdef, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_zero]
  set G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := Set.range (fun i => single (wt i) (c i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0) (wt 0)) with hGdef
  set G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := Set.range (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (c i) (wt i) *
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse ((c 0) ^ 2 * ∏ D : Fin r, τ D ^ (-(wt 0 D))) 0) with hG'def
  set S := Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ G) with hSdef
  set S' := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ G') with hS'def
  have hle : S' ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx.1)
    · beta_reduce
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.squareNorm_mul_inverse_eq hτ (hc 0)]
      exact S.mul_mem (S.pow_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) 2)
        (Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.monomialPower_mem_of_masked hτ R P hPR _ (hwtd i))))
  have hRB : ∀ x ∈ R, ∀ n, IsIntegral S' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x n) ^ 2 * t n) := by
    intro x hx n
    by_cases hx0 : x.coeff n = 0
    · rw [show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x n = 0 by simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, hx0]]
      simpa using (isIntegral_zero : IsIntegral S' (0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    · have hn : ∀ D, ¬ P D → n D = 0 :=
        fun D hD => hnP D hD x hx n (Finsupp.mem_support_iff.2 hx0)
      have hm : t n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ n := by simp only [htdef, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask_eq_self P hn]
      rw [hm]
      apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_of_mem
      refine Algebra.subset_adjoin (Or.inl ?_)
      refine ⟨R.mul_mem (R.pow_mem (hR x hx n) 2) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.monomialPower_mem_of_masked hτ R P hPR n hn), ?_⟩
      rw [show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x n = single n (x.coeff n) from rfl, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _
  have hG : ∀ g ∈ G, ∃ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree g n ∧ IsIntegral S' (g ^ 2 * t n) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨wt i - wt 0, by beta_reduce; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_mul_monomialInverse]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single _ _, ?_⟩
    beta_reduce
    have hm : t (wt i - wt 0) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (wt i - wt 0) := by
      simp only [htdef, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.mask_eq_self P (hwtd i)]
    rw [hm, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.squareNorm_mul_inverse_eq hτ (hc 0)]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_of_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  have hB : ∀ s ∈ S, IsIntegral S' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component s 0) := by
    intro s hs
    have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.component_sq_mul_isIntegral_adjoin t ht R S' hRB G hG s hs 0
    rw [ht0, mul_one] at h
    exact IsIntegral.of_pow two_pos h
  apply le_antisymm
  · intro x hx
    refine ⟨?_, hx.2⟩
    have hxS : IsIntegral S x := (mem_integralClosure_iff _ _).1 hx.1
    exact (mem_integralClosure_iff _ _).2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_of_component_zero S S' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_zero_of_mem_constants hx.2) hxS hB)
  · intro x hx
    exact ⟨(mem_integralClosure_iff _ _).2
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_mono hle ((mem_integralClosure_iff _ _).1 hx.1)), hx.2⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.IntegralClosureFormula
