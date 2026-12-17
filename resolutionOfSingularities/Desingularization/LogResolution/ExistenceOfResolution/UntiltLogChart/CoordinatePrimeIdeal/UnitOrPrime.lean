import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.SpanPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.UnitOrPrime
section

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K}
  {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.dvd_coord_iff_mem_span (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {i : Fin c.n} (hα : c.C.α i ≠ 0) (s : c.S) :
    (∃ h : c.S, c.σ s = c.σ (c.C.coord i) * c.σ h) ↔ s ∈ Ideal.span {(p : c.S), c.C.coord i} := by
  have hker : ∀ s, c.σ s = 0 ↔ s ∈ Ideal.span {c.C.equation p} := fun s => by rw [← c.ker, RingHom.mem_ker]
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_p_eq_chartEquation_add_coord_mul p c.C hα
  have hσp : c.σ (p : c.S) = c.σ (c.C.coord i) * c.σ w := by
    have h0 : c.σ (c.C.equation p) = 0 := (hker _).2 (Ideal.subset_span rfl)
    rw [hw, map_add, h0, zero_add, map_mul]
  constructor
  · rintro ⟨h, hh⟩
    have h1 : s - c.C.coord i * h ∈ Ideal.span {c.C.equation p} := (hker _).1 (by rw [map_sub, map_mul, hh, sub_self])
    have h2 : s = (s - c.C.coord i * h) + c.C.coord i * h := by ring
    rw [h2]
    refine add_mem ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    exact (Ideal.span_singleton_le_iff_mem _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.chartEquation_mem_span_p_coord p c.C hα) h1
  · intro hs
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hs
    exact ⟨a * w + b, by rw [← hab, map_add, map_mul, map_mul, hσp, map_add, map_mul]; ring⟩

end

end

section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartCoordIsUnitOrPrime (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.ChartCoordIsUnitOrPrime k := by
  intro K _ _ _ p _ π U c R hR i hα
  obtain ⟨q, hq, rfl⟩ := hR
  by_cases hxq : c.σ (c.C.coord i) ∈ q
  · right
    have hker : ∀ s, c.σ s = 0 ↔ s ∈ Ideal.span {c.C.equation p} := fun s => by rw [← c.ker, RingHom.mem_ker]
    haveI : q.IsPrime := hq
    set Q : Ideal c.S := q.comap c.σ with hQ
    have hFQ : c.C.equation p ∈ Q := by
      rw [hQ, Ideal.mem_comap, (hker _).2 (Ideal.subset_span rfl)]; exact q.zero_mem
    have htQ : c.C.coord i ∈ Q := hxq
    have hpQ : (p : c.S) ∈ Q := by
      obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_p_eq_chartEquation_add_coord_mul p c.C hα
      rw [hw]; exact Q.add_mem hFQ (Q.mul_mem_right _ htQ)
    have hx0 : ((c.σ (c.C.coord i) : c.A) : K) ≠ 0 := by
      intro h0
      have : c.σ (c.C.coord i) = 0 := Subtype.ext h0
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.coord_not_mem_span_chartEquation p c.C Q hα hFQ htQ ((hker _).1 this)
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt c.A q (c.σ (c.C.coord i)).2, hx0, ?_⟩
    rintro a ha b hb ⟨e, he, hab⟩
    obtain ⟨a0, s1, hs1, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).1 ha
    obtain ⟨b0, s2, hs2, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).1 hb
    obtain ⟨e0, s3, hs3, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).1 he
    have n1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs1
    have n2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs2
    have n3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs3
    have hK : (a0 : K) * b0 * s3 = ((e0 * s1 * s2 : c.A) : K) * ((c.σ (c.C.coord i) : c.A) : K) := by
      push_cast
      field_simp at hab
      linear_combination hab
    obtain ⟨α, rfl⟩ := c.surj a0
    obtain ⟨β, rfl⟩ := c.surj b0
    obtain ⟨μ, rfl⟩ := c.surj s3
    obtain ⟨η, hη⟩ := c.surj (e0 * s1 * s2)
    have hm : μ * α * β ∈ Ideal.span {(p : c.S), c.C.coord i} := by
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.dvd_coord_iff_mem_span c hα _).1 ⟨η, ?_⟩
      apply Subtype.ext
      rw [hη]
      simp only [map_mul, Subalgebra.coe_mul]
      push_cast at hK ⊢
      linear_combination hK
    have hμ : μ ∉ Q := hs3
    have res : ∀ (f : c.S) (s : c.A), s ∉ q → (∃ μ', μ' ∉ Q ∧ μ' * f ∈ Ideal.span {(p : c.S), c.C.coord i}) →
        ∃ d ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q, ((c.σ f : c.A) : K) / (s : K) = d * ((c.σ (c.C.coord i) : c.A) : K) := by
      rintro f s hs ⟨μ', hμ', hf⟩
      obtain ⟨h, hh⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.dvd_coord_iff_mem_span c hα _).2 hf
      have hμ0 : c.σ μ' ∉ q := hμ'
      have n4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hμ0
      have n5 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs
      refine ⟨((c.σ h : c.A) : K) / ((c.σ μ' * s : c.A) : K),
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).2 ⟨c.σ h, c.σ μ' * s, fun hm' => (hq.mem_or_mem hm').elim hμ0 hs, rfl⟩, ?_⟩
      have hK' := congrArg (fun z : c.A => (z : K)) hh
      simp only [map_mul, Subalgebra.coe_mul] at hK' ⊢
      field_simp
      linear_combination hK'
    rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_mul_mem_span_of_mul_mul_mem p c.C Q i hpQ htQ hμ hm with h1 | h1
    · exact Or.inl (res α s1 hs1 h1)
    · exact Or.inr (res β s2 hs2 h1)
  · left
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_of_not_mem hxq

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.UnitOrPrime
