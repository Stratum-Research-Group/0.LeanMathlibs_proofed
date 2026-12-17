import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionData.ValuationSmulBound
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.EulerOperator
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

theorem of_isAlgClosedNontrivialCountableValued {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (d : Fin n → Derivation k K K) (τ τ₂ : Fin n → K) (E δ t F : ℝ≥0) (a : K)
    (hbasis : IsTranscendenceBasis k τ)
    (hτ1 : ∀ l, v (τ l) ≤ 1) (hτE : ∀ l, 1 ≤ E * v (τ l)) (hdτ : ∀ i l, d i (τ l) = if i = l then τ l else 0)
    (hsmall : δ * E * E < v a)
    (key : ∀ h, v h ≤ 1 → ∃ b : Fin n → K, (∀ j, v (b j) ≤ 1) ∧ ∀ i, v (a * d i h - ∑ j, b j * d i (τ₂ j)) ≤ δ * E)
    (hτ₂0 : ∀ j, τ₂ j ≠ 0) (hτ₂1 : ∀ j, v (τ₂ j) ≤ 1)
    (hscale : ∀ g : K, g ≠ 0 → ∃ c : k, v (algebraMap k K c * g) ≤ 1 ∧ 1 ≤ t * v (algebraMap k K c * g))
    (hF : t ≤ F * v a) :
    IsTranscendenceBasis k τ₂ ∧ ∃ d' : Fin n → Derivation k K K,
      (∀ i j, d' i (τ₂ j) = if i = j then τ₂ j else 0) ∧ ∀ i g, v (d' i g) ≤ F * v g := by
  obtain ⟨C, hC1, hC2⟩ := exists_of_isAlgClosedNontrivialCountableValued v (fun i => (d i : K → K)) τ τ₂ E δ a hτ1 hτE hdτ hsmall key
  have hapos : 0 < v a := lt_of_le_of_lt zero_le hsmall
  let d' : Fin n → Derivation k K K := fun j => τ₂ j • ∑ i, C j i • d i
  have happ : ∀ j g, d' j g = τ₂ j * ∑ i, C j i * d i g := by
    intro j g
    change (τ₂ j • ∑ i, C j i • d i) g = _
    rw [Derivation.smul_apply, smul_eq_mul]
    congr 1
    have h1 := map_sum (Derivation.coeFnAddMonoidHom : Derivation k K K →+ (K → K))
      (fun i => C j i • d i) Finset.univ
    have h2 := congrFun h1 g
    rw [Finset.sum_apply] at h2
    exact h2
  have hdual : ∀ i j, d' i (τ₂ j) = if i = j then τ₂ j else 0 := by
    intro i j
    rw [happ, hC1]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  refine ⟨?_, d', hdual, ?_⟩
  · exact (TaylorAlgebra.algebraicIndependent_of_dual hdual hτ₂0).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      hbasis.lift_cardinalMk_eq_trdeg.ge
  · intro j g
    by_cases hg : g = 0
    · simp [hg]
    obtain ⟨c, hc1, hc2⟩ := hscale g hg
    have hcpos : 0 < v (algebraMap k K c) := by
      rw [pos_iff_ne_zero]
      intro h0
      rw [map_mul, h0, zero_mul, mul_zero] at hc2
      exact absurd hc2 (not_le.2 one_pos)
    have h1 := hC2 _ hc1 j
    have h2 : d' j (algebraMap k K c * g) = algebraMap k K c * d' j g := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    have h3 : v (algebraMap k K c) * (v (d' j g) * v a) ≤ 1 := by
      have e : algebraMap k K c * d' j g * a
          = τ₂ j * (a * ∑ i, C j i * d i (algebraMap k K c * g)) := by
        rw [← h2, happ]; ring
      calc v (algebraMap k K c) * (v (d' j g) * v a) = v (algebraMap k K c * d' j g * a) := by
            rw [map_mul, map_mul, mul_assoc]
        _ = v (τ₂ j) * v (a * ∑ i, C j i * d i (algebraMap k K c * g)) := by rw [e, map_mul]
        _ ≤ 1 := mul_le_one' (hτ₂1 j) h1
    have h4 : v (algebraMap k K c) * (v (d' j g) * v a)
        ≤ v (algebraMap k K c) * (F * v g * v a) := by
      calc v (algebraMap k K c) * (v (d' j g) * v a) ≤ 1 := h3
        _ ≤ t * v (algebraMap k K c * g) := hc2
        _ ≤ F * v a * v (algebraMap k K c * g) := by gcongr
        _ = v (algebraMap k K c) * (F * v g * v a) := by rw [map_mul]; ring
    have h5 := le_of_mul_le_mul_left h4 hcpos
    exact le_of_mul_le_mul_right h5 hapos

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer
