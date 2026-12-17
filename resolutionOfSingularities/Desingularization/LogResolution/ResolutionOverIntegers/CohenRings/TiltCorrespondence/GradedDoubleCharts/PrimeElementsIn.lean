import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MonomialExponentUniqueness
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.eq_of_mem_nonUnitsIn_iff {A E E' : Subalgebra k K} (hE : E ∈ spec A) (hE' : E' ∈ spec A)
    (h : ∀ a ∈ A, a ∈ nonUnitsIn E ↔ a ∈ nonUnitsIn E') : E = E' := by
  obtain ⟨Q, hQ, rfl⟩ := hE
  obtain ⟨Q', hQ', rfl⟩ := hE'
  have key : ∀ (Q Q' : Ideal A), Q.IsPrime → Q'.IsPrime →
      (∀ a ∈ A, a ∈ nonUnitsIn (localizationAt A Q) ↔ a ∈ nonUnitsIn (localizationAt A Q')) → Q ≤ Q' := by
    intro Q Q' hQ hQ' h a ha
    by_contra hna
    have h1 : (a : K) ∈ nonUnitsIn (localizationAt A Q) :=
      ⟨ExistsZariskiChartOnPolynomialExtension.le_localizationAt A Q a.2, ExistsZariskiChartOnPolynomialExtension.not_isUnitIn_localizationAt_of_mem hQ ha⟩
    exact ((h a a.2).1 h1).2 (ExistsZariskiChartOnPolynomialExtension.isUnitIn_localizationAt hna)
  have : Q = Q' := le_antisymm (key Q Q' hQ hQ' h) (key Q' Q hQ' hQ fun a ha => (h a ha).symm)
  subst this
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.exists_isUnitIn_eq_mul_of_spanIn_eq {R : Subalgebra k K} {a b : K} (hb0 : b ≠ 0) (h : spanIn R {a} = spanIn R {b}) :
    ∃ w, IsUnitIn R w ∧ a = w * b := by
  have ha : a ∈ spanIn R {b} := h ▸ Submodule.subset_span rfl
  have hb : b ∈ spanIn R {a} := h.symm ▸ Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hb
  rw [Subalgebra.smul_def] at hc hd
  have hcd : (d : K) * c = 1 := by
    have : b * 1 = b * ((d : K) * c) := by
      rw [mul_one]; nth_rewrite 1 [← hd]; rw [← hc]; ring
    exact (mul_left_cancel₀ hb0 this).symm
  have hc0 : (c : K) ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hcd
    exact zero_ne_one hcd
  refine ⟨c, ⟨c.2, hc0, ?_⟩, hc.symm⟩
  have : (c : K)⁻¹ = d := (eq_inv_of_mul_eq_one_left hcd).symm
  rw [this]
  exact d.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.isPrimeElementIn_of_spanIn_eq_nonUnitsIn {R E : Subalgebra k K} {y : K} (hRE : R ≤ E) (hy : y ∈ R) (hy0 : y ≠ 0)
    (h : spanIn R {y} = {f | f ∈ R ∧ f ∈ nonUnitsIn E}) : IsPrimeElementIn R y ∧ ¬ IsUnitIn R y := by
  have hmem : ∀ f, f ∈ R → f ∈ nonUnitsIn E → ∃ c ∈ R, f = c * y := fun f hf hfE => by
    have : f ∈ spanIn R {y} := by rw [h]; exact ⟨hf, hfE⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, c.2, by rw [← hc, Subalgebra.smul_def]; rfl⟩
  have hyN : y ∈ nonUnitsIn E := by
    have : y ∈ spanIn R {y} := Submodule.subset_span rfl
    rw [h] at this
    exact this.2
  refine ⟨⟨hy, hy0, fun a ha b hb ⟨c, hc, he⟩ => ?_⟩, fun hu => hyN.2 ⟨hRE hu.1, hu.2.1, hRE hu.2.2⟩⟩
  have hab : a * b ∈ nonUnitsIn E := by
    have h1 : a * b ∈ spanIn R {y} := by
      rw [he]; exact Submodule.mem_span_singleton.2 ⟨⟨c, hc⟩, by rw [Subalgebra.smul_def]; rfl⟩
    rw [h] at h1
    exact h1.2
  by_cases haE : IsUnitIn E a
  · by_cases hbE : IsUnitIn E b
    · exact absurd (ExistsZariskiChartOnPolynomialExtension.isUnitIn_mul haE hbE) hab.2
    · exact Or.inr (hmem b hb ⟨hRE hb, hbE⟩)
  · exact Or.inl (hmem a ha ⟨hRE ha, haE⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.dividesIn_one_of_dividesIn_isUnitIn {R : Subalgebra k K} {y z : K} (hz : IsUnitIn R z) (h : DividesIn R y z) : DividesIn R y 1 := by
  obtain ⟨c, hc, e⟩ := h
  exact ⟨c * z⁻¹, mul_mem hc hz.2.2, by rw [mul_right_comm, ← e, mul_inv_cancel₀ hz.2.1]⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
