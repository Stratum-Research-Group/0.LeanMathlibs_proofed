import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.SpanPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.AlgebraParametrization
section

universe w v

variable {n : ℕ} {S : Type w} [CommRing S] {k K : Type v} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chart_parametrizes_algebra (p : ℕ) [Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (g : S →+* K)
    (hker : ∀ s, g s = 0 → s ∈ Ideal.span {C.equation p}) (hF0 : g (C.equation p) = 0) (Q : Ideal S) [Q.IsPrime] (hFQ : C.equation p ∈ Q)
    (R : Subalgebra k K) (hR1 : ∀ s, g s ∈ R) (hR2 : ∀ μ, μ ∉ Q → (g μ)⁻¹ ∈ R)
    (hR3 : ∀ r ∈ R, ∃ s μ, μ ∉ Q ∧ r * g μ = g s) (l : Fin n) (hα : C.α l ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (g (C.coord l)) ∨ Prime (⟨g (C.coord l), hR1 _⟩ : R) := by
  have hspan : Ideal.span {C.equation p} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hFQ
  have hne : ∀ μ, μ ∉ Q → g μ ≠ 0 := fun μ hμ h0 => hμ (hspan (hker μ h0))
  have hsub : ∀ a b, g a = g b → a - b ∈ Ideal.span {C.equation p} := fun a b h =>
    hker _ (by rw [map_sub, h, sub_self])
  by_cases ht : C.coord l ∈ Q
  · right
    obtain ⟨w0, hw0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_p_eq_chartEquation_add_coord_mul p C hα
    have hp : (p : S) ∈ Q := by rw [hw0]; exact Q.add_mem hFQ (Q.mul_mem_right _ ht)
    have hFF := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.chartEquation_mem_span_p_coord p C hα
    have hFFle : Ideal.span {C.equation p} ≤ Ideal.span {(p : S), C.coord l} :=
      (Ideal.span_singleton_le_iff_mem _).2 hFF
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have : g (C.coord l) = 0 := congrArg Subtype.val h0
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.coord_not_mem_span_chartEquation p C Q hα hFQ ht (hker _ this)
    · rintro ⟨u, hu⟩
      obtain ⟨s, μ, hμ, e⟩ := hR3 _ (u⁻¹ : Rˣ).1.2
      have h1 : g (C.coord l) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
        have := congrArg Subtype.val (Units.mul_inv u)
        rw [hu] at this
        simpa using this
      have h2 : g (C.coord l * s) = g μ := by
        rw [map_mul, ← e, ← mul_assoc, h1, one_mul]
      have h3 := hspan (hsub _ _ h2)
      have h4 : μ = C.coord l * s - (C.coord l * s - μ) := by ring
      exact hμ (h4 ▸ Q.sub_mem (Q.mul_mem_right _ ht) h3)
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨⟨c, hc⟩, hd⟩
      have hd' : a * b = g (C.coord l) * c := congrArg Subtype.val hd
      obtain ⟨sa, μa, hμa, ea⟩ := hR3 a ha
      obtain ⟨sb, μb, hμb, eb⟩ := hR3 b hb
      obtain ⟨sc, μc, hμc, ec⟩ := hR3 c hc
      have hg : g (μc * sa * sb) = g (C.coord l * sc * μa * μb) := by
        simp only [map_mul]
        rw [← ea, ← eb, ← ec]
        linear_combination (g μa * g μb * g μc) * hd'
      have hmem : μc * sa * sb ∈ Ideal.span {(p : S), C.coord l} := by
        have e1 : μc * sa * sb = (μc * sa * sb - C.coord l * sc * μa * μb) + C.coord l * (sc * μa * μb) := by ring
        rw [e1]
        exact Ideal.add_mem _ (hFFle (hsub _ _ hg))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      have key : ∀ (s μ : S) (x : K), μ ∉ Q → x ∈ R → x * g μ = g s →
          (∃ μ', μ' ∉ Q ∧ μ' * s ∈ Ideal.span {(p : S), C.coord l}) →
          ∃ d : R, x = g (C.coord l) * d := by
        rintro s μ x hμ hx e ⟨μ', hμ', hm⟩
        obtain ⟨u1, u2, hu⟩ := Ideal.mem_span_pair.1 hm
        have e2 : g μ' * g s = g (C.coord l) * g (u1 * w0 + u2) + g (u1 * C.equation p) := by
          rw [← map_mul, ← map_mul, ← map_add, ← hu, hw0]; congr 1; ring
        have e3 : g (u1 * C.equation p) = 0 := by
          rw [map_mul, hF0, mul_zero]
        rw [e3, add_zero] at e2
        have hμ0 := hne μ hμ
        have hμ'0 := hne μ' hμ'
        refine ⟨⟨g (u1 * w0 + u2) * (g μ')⁻¹ * (g μ)⁻¹,
          mul_mem (mul_mem (hR1 _) (hR2 _ hμ')) (hR2 _ hμ)⟩, ?_⟩
        show x = g (C.coord l) * (g (u1 * w0 + u2) * (g μ')⁻¹ * (g μ)⁻¹)
        field_simp
        linear_combination (g μ') * e + e2
      rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_mul_mem_span_of_mul_mul_mem p C Q l hp ht hμc hmem with h | h
      · left
        obtain ⟨d, hd⟩ := key sa μa a hμa ha ea h
        exact ⟨d, Subtype.ext hd⟩
      · right
        obtain ⟨d, hd⟩ := key sb μb b hμb hb eb h
        exact ⟨d, Subtype.ext hd⟩
  · left
    exact ⟨hR1 _, hne _ ht, hR2 _ ht⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.AlgebraParametrization
