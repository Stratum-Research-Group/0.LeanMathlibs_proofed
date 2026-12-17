import Desingularization.FunctorialResolution.BlowupChartFiniteness.Conditions
import Desingularization.FunctorialResolution.BlowupChartFiniteness.DenominatorIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartFiniteness

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

lemma mem_nonZeroDivisors_left {a b : A} (h : a * b ∈ nonZeroDivisors A) : a ∈ nonZeroDivisors A := by
  exact (mul_mem_nonZeroDivisors.mp h).1

lemma isUnit_algebraMap_of_nonZeroDivisor {a : A} (ha : a ∈ nonZeroDivisors A) : IsUnit (algebraMap A K a) := by
  exact IsLocalization.map_units K (⟨a, ha⟩ : nonZeroDivisors A)

private lemma mem_blowupSubalgebra_of_mem_adjoin {S T : Set K} {w x : K}
    (hx : x ∈ Algebra.adjoin A (S ∪ (fun n => n * Ring.inverse w) '' T)) :
    x ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) S T w := by
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra
  show x ∈ integralClosure _ K
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin A (S ∪ (fun n => n * Ring.inverse w) '' T)))

lemma fraction_mem_chart {mc : ℕ} (cc : Fin mc → A) {𝔟 : Ideal A} (hspan : Ideal.span (Set.range cc) = 𝔟) (u : A) {b : A}
    (hb : b ∈ 𝔟) : algebraMap A K b * Ring.inverse (algebraMap A K u) ∈ centerChart (K := K) cc u := by
  rw [← hspan] at hb
  obtain ⟨r, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
  unfold centerChart
  apply mem_blowupSubalgebra_of_mem_adjoin
  rw [map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [map_mul, mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩))

lemma mul_inverse_eq_mul_inverse_product {c c' : A} (hnz : c * c' ∈ nonZeroDivisors A) {a : A} : algebraMap A K a * Ring.inverse (algebraMap A K c) =
    algebraMap A K (a * c') * Ring.inverse (algebraMap A K (c * c')) := by
  have h1 : c ∈ nonZeroDivisors A := mem_nonZeroDivisors_left hnz
  have h2 : c' ∈ nonZeroDivisors A := mem_nonZeroDivisors_left (by rwa [mul_comm] at hnz)
  obtain ⟨u1, hu1⟩ := isUnit_algebraMap_of_nonZeroDivisor (K := K) h1
  obtain ⟨u2, hu2⟩ := isUnit_algebraMap_of_nonZeroDivisor (K := K) h2
  rw [map_mul, map_mul, ← hu1, ← hu2, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv,
    Units.val_mul]
  have hu : (u2 : K) * ↑u2⁻¹ = 1 := Units.mul_inv u2
  linear_combination (-(algebraMap A K a * ↑u1⁻¹)) * hu

variable {k : Type u} [Field k] [Algebra k A] {Q : BigradedData A K} {𝔠 IS : Ideal A} {s : Finset ℕ} {e : ℕ → K}
  {mc : ℕ} {cc : Fin mc → A} {c c' : A} {hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)}
  {hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)} {hnz : c * c' ∈ nonZeroDivisors A}
  {ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'} {g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')}

lemma chart_le_generatorChart : centerChart (K := K) cc (c * c') ≤ normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
  intro x hx
  unfold normalizedChartSubalgebra
  exact mem_blowupSubalgebra_of_mem_adjoin (Algebra.subset_adjoin (Or.inl hx))

lemma div_mem_generatorChart (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) (hc'I : c' ∈ 𝔠 * IS) {a : A} (ha : a ∈ 𝔠) :
    algebraMap A K a * Ring.inverse (algebraMap A K c) ∈ normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
  rw [mul_inverse_eq_mul_inverse_product hnz]
  exact chart_le_generatorChart (fraction_mem_chart cc hspan _ (Ideal.mul_mem_mul ha hc'I))

lemma ratio_mem_generatorChart (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) (hc'I : c' ∈ 𝔠 * IS) :
    algebraMap A K c' * Ring.inverse (algebraMap A K c) ∈ normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
  have ha : c' ∈ 𝔠 := (Ideal.mul_le_left : 𝔠 * IS ≤ 𝔠) hc'I
  exact div_mem_generatorChart (a := c') hspan hc'I ha

lemma ratio_mem_span_second_ideal (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) (hc'I : c' ∈ 𝔠 * IS) :
    (⟨_, ratio_mem_generatorChart hspan hc'I⟩ : normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) ∈
      Ideal.span {z : normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g | ∃ b ∈ IS, (z : K) = algebraMap A K b} := by
  suffices H : ∀ t ∈ 𝔠 * IS, ∃ h : algebraMap A K t * Ring.inverse (algebraMap A K c) ∈
      normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g,
      (⟨_, h⟩ : normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) ∈
        Ideal.span {z : normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g | ∃ b ∈ IS, (z : K) = algebraMap A K b} by
    obtain ⟨_, h⟩ := H c' hc'I
    exact h
  intro t ht
  refine Submodule.mul_induction_on ht ?_ ?_
  · intro m hm n hn
    refine ⟨div_mem_generatorChart hspan hc'I (Ideal.mul_mem_right n 𝔠 hm), ?_⟩
    have hsplit : (⟨algebraMap A K (m * n) * Ring.inverse (algebraMap A K c),
        div_mem_generatorChart hspan hc'I (Ideal.mul_mem_right n 𝔠 hm)⟩ :
          normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) =
        algebraMap A _ n * ⟨_, div_mem_generatorChart hspan hc'I hm⟩ := by
      apply Subtype.ext
      simp only [map_mul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      ring
    rw [hsplit]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨n, hn, rfl⟩)
  · rintro x y ⟨hx, hxs⟩ ⟨hy, hys⟩
    have hxy : algebraMap A K (x + y) * Ring.inverse (algebraMap A K c) ∈
        normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
      rw [map_add, add_mul]
      exact add_mem hx hy
    refine ⟨hxy, ?_⟩
    have hsum : (⟨_, hxy⟩ : normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) =
        ⟨_, hx⟩ + ⟨_, hy⟩ := by
      apply Subtype.ext
      simp only [map_add, add_mul, Subalgebra.coe_add]
    rw [hsum]
    exact Ideal.add_mem _ hxs hys

end

end Desingularization.FunctorialResolution.BlowupChartFiniteness
