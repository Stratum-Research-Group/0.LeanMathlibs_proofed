import Desingularization.SemistableReduction.LogChartAlgebra.SpanQuotients
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_nonUnits_localization_of_mem {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {y : A} (hy : y ∈ p) :
    (y : K) ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) := by
  refine ⟨le_localizationAt A p y.2, fun hU => ?_⟩
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 hU.2.2
  have b0 := coe_ne_zero_of_not_mem hb
  have y0 := hU.2.1
  have hba : b = a * y := Subtype.ext (by
    show (b : K) = (a : K) * (y : K)
    rw [eq_div_iff b0] at e
    rw [← e, mul_comm, ← mul_assoc, mul_inv_cancel₀ y0, one_mul])
  exact hb (hba ▸ p.mul_mem_left a hy)

theorem valuation_lt_one_of_mem_nonUnits {O : Subalgebra k K} (h : IsValuationSubalgebra O) {x : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits O) :
    (valuationSubring O h).valuation x < 1 := by
  rcases lt_or_eq_of_le ((valuation_le_one_iff h).2 hx.1) with h1 | h1
  · exact h1
  · exfalso
    apply hx.2
    have x0 : x ≠ 0 := by rintro rfl; simp at h1
    refine ⟨hx.1, x0, (valuation_le_one_iff h).1 ?_⟩
    rw [map_inv₀, h1, inv_one]

theorem exists_isValuationSubalgebra_not_mem_span (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} {I : Set K} {f : K} {N : Set K}
    (hN : N ⊆ (R : Set K)) (hu : ∀ e ∈ Submodule.span R N, Desingularization.LogRegularModels.IsUnitIn R (1 - e)) (hf : f ∉ Desingularization.LogRegularModels.integralClosureIdeal R I) :
    ∃ O, IsValuationSubalgebra O ∧ R ≤ O ∧ (∀ x ∈ N, x ∈ Desingularization.LogRegularModels.nonUnits O) ∧ f ∉ Desingularization.LogRegularModels.spanIn O I := by
  have f0 : f ≠ 0 := fun e => hf (e ▸ zero_mem_integralClosure R I)
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ (spanQuotientsIdeal_ne_top_of_not_mem hN hu hf)
  have hMp := hM.isPrime
  have hP : Desingularization.LogRegularModels.localizationAt (adjoinQuotients R I f) M ∈ Desingularization.LogRegularModels.spec (adjoinQuotients R I f) := ⟨M, hMp, rfl⟩
  obtain ⟨O, hO, hdom⟩ := hB.val_ex ((hB.spec_iff.1 hP).1)
  have hCO : adjoinQuotients R I f ≤ O := (le_localizationAt _ M).trans hdom.1
  have hRC : R ≤ adjoinQuotients R I f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hgen : ∀ y : adjoinQuotients R I f, (y : K) ∈ (fun x => x / f) '' I ∪ N → (y : K) ∈ Desingularization.LogRegularModels.nonUnits O := fun y hy =>
    hdom.2 (mem_nonUnits_localization_of_mem hMp (hJM (Ideal.subset_span (show y ∈ {y : adjoinQuotients R I f | (y : K) ∈ _} from hy))))
  refine ⟨O, hO, hRC.trans hCO, fun x hx => hgen ⟨x, hRC (hN hx)⟩ (Or.inr hx), fun hfO => ?_⟩
  have hI : ∀ x ∈ I, (valuationSubring O hO).valuation x < (valuationSubring O hO).valuation f := by
    intro x hx
    have hxC : x / f ∈ adjoinQuotients R I f := Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
    have := valuation_lt_one_of_mem_nonUnits hO (hgen ⟨x / f, hxC⟩ (Or.inl ⟨x, hx, rfl⟩))
    rw [map_div₀] at this
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 f0))).1 this
  have := valuation_lt_pow_of_mem_span_pow hO le_rfl f0 hI 1 le_rfl f (by rw [pow_one]; exact hfO)
  rw [pow_one] at this
  exact lt_irrefl _ this

theorem mem_integralClosure_iff_forall_valuation (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} {I : Set K} {f : K} :
    f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → R ≤ O → f ∈ Desingularization.LogRegularModels.spanIn O I := by
  refine ⟨fun hf O hO hRO => mem_span_of_mem_integralClosure_of_le hf hO hRO, fun h => by_contra fun hf => ?_⟩
  have hu : ∀ e ∈ Submodule.span R (∅ : Set K), Desingularization.LogRegularModels.IsUnitIn R (1 - e) := by
    intro e he
    rw [Submodule.span_empty, Submodule.mem_bot] at he
    subst he
    rw [sub_zero]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  obtain ⟨O, hO, hRO, -, hn⟩ := exists_isValuationSubalgebra_not_mem_span hB (Set.empty_subset _) hu hf
  exact hn (h O hO hRO)

theorem mem_integralClosure_iff_forall_dominates (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} {I : Set K} {f : K} (hR : IsLocalSubalgebra R) :
    f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → Desingularization.LogRegularModels.Dominates O R → f ∈ Desingularization.LogRegularModels.spanIn O I := by
  refine ⟨fun hf O hO hd => mem_span_of_mem_integralClosure_of_le hf hO hd.1, fun h => by_contra fun hf => ?_⟩
  have hu : ∀ e ∈ Submodule.span R (Desingularization.LogRegularModels.nonUnits R), Desingularization.LogRegularModels.IsUnitIn R (1 - e) := by
    intro e he
    have he' : e ∈ Desingularization.LogRegularModels.nonUnits R := by rw [← hB.nonU_add hR]; exact he
    exact (hR e he'.1).resolve_left he'.2
  obtain ⟨O, hO, hRO, hN, hn⟩ := exists_isValuationSubalgebra_not_mem_span hB (N := Desingularization.LogRegularModels.nonUnits R) (fun x hx => hx.1) hu hf
  exact hn (h O hO ⟨hRO, hN⟩)

end Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties
