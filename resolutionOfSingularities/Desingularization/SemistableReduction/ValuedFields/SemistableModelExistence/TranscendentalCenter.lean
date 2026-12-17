import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ToricChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.ToricChart

theorem exists_monomial_center_of_transcendental {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [IsAlgClosed Ω] (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hT : ValuationCharts.ToricAdjacentChart k Ω w) (hR : IsRefinement k Ω w) : DomainCondition k Ω w := by
  classical
  intro l U ψ hLocalUniformization hSt hψ hCf hU1 hpot K hK A hA Ψ hΨ
  obtain ⟨-, hU, hRS, -⟩ := hSt
  have hψp : (∏ P ∈ ψ, P) ≠ 0 := Finset.prod_ne_zero_iff.2 hψ
  obtain ⟨c, hcl, hroot, hc0⟩ := exists_constant w l U (∏ P ∈ ψ, P) hpot
  have htr : Transcendental l (U - c) := transcendental_sub hU hcl
  have hU0 : U - c ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hUne : U ≠ 0 := fun h => hU (h ▸ isAlgebraic_zero)
  have hwU0 : w (U - c) ≤ w U := by
    rcases hc0 with h | h
    · rw [h, sub_zero]
    · exact h.le
  have hwc : w c ≤ 1 := by
    have : c = U - (U - c) := by ring
    rw [this]
    exact Valuation.map_sub_le _ hU1.le (hwU0.trans hU1.le)
  have hA' := isAffine_sup w hw hA hcl hwc
  set Φ := ψ.image (taylor c) with hΦdef
  have hΦ0 : ∀ φ ∈ Φ, φ ≠ 0 := by
    intro φ hφ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hφ
    rw [Ne, taylor_eq_zero]; exact hψ P hP
  obtain ⟨g, hg, h, hh, hcgh⟩ := (hA.2.2 c).1 hcl
  obtain ⟨hd, hdA, hd0, hcd⟩ : ∃ hd ∈ A, hd ≠ 0 ∧ c * hd ∈ A := by
    by_cases h0 : h = 0
    · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
      rw [hcgh, h0, div_zero, zero_mul]; exact zero_mem _
    · refine ⟨h, hh, h0, ?_⟩
      rw [hcgh, div_mul_cancel₀ _ h0]; exact hg
  have hAl : ∀ f ∈ A, f ∈ l := fun f hf => (hA.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩
  let Ψ0 := (insert c (insert hd (Ψ ∪ Φ.biUnion Polynomial.coeffs))).filter (· ≠ 0)
  have hΨ0 : ∀ a ∈ Ψ0, a ∈ l ∧ a ≠ 0 := by
    intro a ha
    obtain ⟨ha, ha0⟩ := Finset.mem_filter.1 ha
    refine ⟨?_, ha0⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hcl
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hAl _ hdA
    rcases Finset.mem_union.1 ha with ha | ha
    · exact (hΨ a ha).1
    · obtain ⟨φ, hφ, ha⟩ := Finset.mem_biUnion.1 ha
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hφ
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      exact taylor_coeff_mem l P (hCf P hP) hcl n
  obtain ⟨S, hSden, hSsees⟩ := hLocalUniformization _ hA' Ψ0 hΨ0
  have hMonomial : ∀ a, a ≠ 0 → a ∈ insert c (insert hd (Ψ ∪ Φ.biUnion Polynomial.coeffs)) → S.monomial a :=
    fun a ha0 ha => (hSsees a (Finset.mem_filter.2 ⟨ha, ha0⟩)).1
  have hφM : ∀ φ ∈ Φ, ∀ j, φ.coeff j ≠ 0 → S.monomial (φ.coeff j) := fun φ hφ j hj =>
    hMonomial _ hj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, hφ, coeff_mem_coeffs hj⟩))))
  have hdom : ∀ φ ∈ Φ, ChartDomain w (U - c) φ := by
    intro φ hφ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hφ
    have hP0 : taylor c P ≠ 0 := by rw [Ne, taylor_eq_zero]; exact hψ P hP
    refine dominates_of_roots w (U - c) _ fun s hs => ?_
    have hs' : (taylor c P).eval s = 0 := (mem_roots hP0).1 hs
    rw [taylor_eval] at hs'
    have hr : s + c ∈ (∏ P ∈ ψ, P).roots := (mem_roots hψp).2 (by
      show eval (s + c) (∏ P ∈ ψ, P) = 0
      rw [eval_prod]; exact Finset.prod_eq_zero hP hs')
    have := hroot (s + c) hr
    have e : U - (s + c) = U - c - s := by ring
    rwa [e] at this
  have hKeq : l ⊔ k⟮U - c⟯ = K := (sup_eq hcl).trans hK.symm
  obtain ⟨C', hSR, hxM, hU0M, hφC, hden⟩ := exists_toric_chart hT l K S (U - c) hKeq (lt_of_le_of_lt hwU0 hU1)
    hU0 htr (by rw [sup_eq hcl]; exact hRS) Φ hΦ0 hdom hφM
  have hΨM : ∀ a ∈ Ψ, C'.monomial a := fun a ha =>
    (hMonomial a (hΨ a ha).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ ha)))).of_le hSR hxM
  have hdM : C'.monomial hd :=
    (hMonomial hd hd0 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).of_le hSR hxM
  have hcM : c ≠ 0 → C'.monomial c := fun h0 => (hMonomial c h0 (Finset.mem_insert_self _ _)).of_le hSR hxM
  have hD1 := hden _ hSden
  have hUMemAdjoin : U ∈ (A ⊔ Algebra.adjoin (valuationRing k w) {c}) ⊔ Algebra.adjoin (valuationRing k w) {U - c} := by
    have hc' : c ∈ (A ⊔ Algebra.adjoin (valuationRing k w) {c}) ⊔ Algebra.adjoin (valuationRing k w) {U - c} :=
      (le_sup_left : _ ≤ _ ⊔ Algebra.adjoin (valuationRing k w) {U - c})
        ((le_sup_right : Algebra.adjoin (valuationRing k w) {c} ≤ A ⊔ _) (Algebra.self_mem_adjoin_singleton (valuationRing k w) c))
    have hu' : U - c ∈ (A ⊔ Algebra.adjoin (valuationRing k w) {c}) ⊔ Algebra.adjoin (valuationRing k w) {U - c} :=
      (le_sup_right : Algebra.adjoin (valuationRing k w) {U - c} ≤ _) (Algebra.self_mem_adjoin_singleton (valuationRing k w) _)
    simpa using add_mem hu' hc'
  have hDen : C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {U}) := by
    obtain ⟨D, hAD, hD⟩ := C'.exists_denominatorAlgebra (A ⊔ Algebra.adjoin (valuationRing k w) {U})
    have hUD : U ∈ D :=
      hAD ((le_sup_right : Algebra.adjoin (valuationRing k w) {U} ≤ A ⊔ _) (Algebra.self_mem_adjoin_singleton (valuationRing k w) U))
    have hcD : c ∈ D := (hD c).2 ⟨hd, (le_sup_left : A ≤ A ⊔ _) hdA, hdM,
      (le_sup_left : A ≤ A ⊔ Algebra.adjoin (valuationRing k w) {U}) hcd⟩
    refine hD1.of_hasDenominatorIn ?_ fun g hg => (hD g).1 ?_
    · refine sup_le (fun f hf => hD1.1 ((le_sup_left : _ ≤ _ ⊔ Algebra.adjoin (valuationRing k w) {U - c})
        ((le_sup_left : A ≤ A ⊔ Algebra.adjoin (valuationRing k w) {c}) hf))) ?_
      exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (hD1.1 hUMemAdjoin))
    · have hle : (A ⊔ Algebra.adjoin (valuationRing k w) {c}) ⊔ Algebra.adjoin (valuationRing k w) {U - c} ≤ D :=
        sup_le (sup_le (le_sup_left.trans hAD) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hcD)))
          (Algebra.adjoin_le (Set.singleton_subset_iff.2 (sub_mem hUD hcD)))
      exact hle hg
  let L := (insert ((U - c) / c) Ψ).filter (fun a => C'.monomial a)
  obtain ⟨C'', -, hsees, hmono'', -, -, hden'', -⟩ :=
    hR K C' L (fun a ha => (Finset.mem_filter.1 ha).2) 0 zero_lt_one
  refine ⟨C'', ⟨hden'' _ hDen, fun a ha => hsees a (Finset.mem_filter.2
    ⟨Finset.mem_insert_of_mem ha, hΨM a ha⟩), ?_, ?_⟩, trivial⟩
  · intro P hP
    have := hmono'' _ (hφC _ (Finset.mem_image_of_mem _ hP))
    rwa [taylor_eval, sub_add_cancel] at this
  · intro _
    by_cases hc : c = 0
    · refine ⟨U - c, hmono'' _ hU0M, by rw [hc, sub_zero], ?_⟩
      rw [hc, sub_zero, div_self hUne]; exact one_mem _
    · have hlt : w (U - c) < w U := hc0.resolve_left hc
      have hwc' : w c = w U := by
        have : c = U - (U - c) := by ring
        rw [this]; exact Valuation.map_sub_eq_of_lt_left _ hlt
      refine ⟨c, hmono'' _ (hcM hc), hwc', ?_⟩
      have hq : (U - c) / c ∈ C''.R := by
        have hs := hsees _ (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hU0M.div (hcM hc)⟩)
        refine hs.2.1 ?_
        rw [map_div₀, hwc']; exact div_le_one_of_le₀ hlt.le (by simp)
      have : U / c = 1 + (U - c) / c := by field_simp; ring
      rw [this]; exact add_mem (one_mem _) hq

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
