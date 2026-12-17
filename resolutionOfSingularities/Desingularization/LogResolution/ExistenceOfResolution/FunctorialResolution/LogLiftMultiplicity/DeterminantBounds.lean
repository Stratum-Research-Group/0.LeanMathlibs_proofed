import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.CoordinateExponents
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivativeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.DeterminantBounds
section

universe u

section
variable {K : Type*} [Field K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.det_eq_zero_of_two_rows_supported_on_column {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m K) (c i1 i2 : m)
    (hne : i1 ≠ i2) (h1 : ∀ k, k ≠ c → B i1 k = 0) (h2 : ∀ k, k ≠ c → B i2 k = 0) : B.det = 0 := by
  by_cases hz : B i1 c = 0
  · refine Matrix.det_eq_zero_of_row_eq_zero i1 fun k => ?_
    by_cases hk : k = c
    · rw [hk]; exact hz
    · exact h1 k hk
  · rw [← Matrix.det_updateRow_add_smul_self B hne.symm (-(B i2 c / B i1 c))]
    refine Matrix.det_eq_zero_of_row_eq_zero i2 fun k => ?_
    rw [Matrix.updateRow_self]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = c
    · rw [hk, neg_mul, div_mul_cancel₀ _ hz, add_neg_cancel]
    · rw [h1 k hk, h2 k hk]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_two_le_or_two_pos_of_two_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : 2 ≤ ∑ i ∈ s, f i) :
    (∃ i ∈ s, 2 ≤ f i) ∨ ∃ i1 ∈ s, ∃ i2 ∈ s, i1 ≠ i2 ∧ 1 ≤ f i1 ∧ 1 ≤ f i2 := by
  classical
  by_cases hA : ∃ i ∈ s, 2 ≤ f i
  · exact Or.inl hA
  right
  by_contra hB
  have hlt : ∀ i ∈ s, f i < 2 := fun i hi => by
    by_contra hc
    exact hA ⟨i, hi, by omega⟩
  have hpair : ∀ i1 ∈ s, ∀ i2 ∈ s, i1 ≠ i2 → 1 ≤ f i1 → f i2 = 0 := fun i1 hi1 i2 hi2 hne h1 => by
    by_contra hc
    exact hB ⟨i1, hi1, i2, hi2, hne, h1, by omega⟩
  by_cases hex : ∃ i0 ∈ s, 1 ≤ f i0
  · obtain ⟨i0, hi0, hf⟩ := hex
    rw [← Finset.add_sum_erase s f hi0, Finset.sum_eq_zero (fun i hi =>
      hpair i0 hi0 i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm hf)] at h
    have := hlt i0 hi0
    omega
  · rw [Finset.sum_eq_zero (fun i hi => by
      by_contra hc
      exact hex ⟨i, hi, by omega⟩)] at h
    omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.derivative_eq_zero_of_exponent_pos {p n n' : ℕ} {S S' : Type*} [CommRing S] [CommRing S'] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'}
    (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (ρ : S' →+* K) (l : Fin n') (hρl : ρ (C'.coord l) = 0) (i : Fin n) (hi : i ∈ C.xs)
    (ha : 1 ≤ L.a i l) (k : Fin n') (hk : k ≠ l ∨ 2 ≤ L.a i l) :
    ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' k (L.Φ (C.coord i))) = 0 := by
  classical
  rw [L.hx i hi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), mul_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_mul,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_coord]
  have h0 : L.a i l ≠ 0 := by omega
  simp only [map_add, map_mul, map_pow, hρl, zero_pow h0, zero_mul, zero_add]
  rcases hk with hk | hk
  · simp [Ne.symm hk]
  · have h1 : L.a i l - 1 ≠ 0 := by omega
    simp [zero_pow h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.sum_exponents_le_one_of_det_ne_zero {p n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (ρ : S' →+* K) (hn : n = n')
    (hdet : ρ (Matrix.det (Matrix.of fun i k : Fin n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L i (Fin.cast hn k))) ≠ 0)
    (l : Fin n') (hρl : ρ (C'.coord l) = 0) : ∑ i ∈ C.xs, L.a i l ≤ 1 := by
  classical
  by_contra hgt
  have h2 : 2 ≤ ∑ i ∈ C.xs, L.a i l := by omega
  rw [RingHom.map_det] at hdet
  have hBe : ∀ i k, ρ.mapMatrix (Matrix.of fun i k : Fin n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian L i (Fin.cast hn k)) i k =
      ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' (Fin.cast hn k) (L.Φ (C.coord i))) := fun i k => rfl
  have hc : ∀ k : Fin n, k ≠ Fin.cast hn.symm l → Fin.cast hn k ≠ l := by
    intro k hk h
    apply hk
    ext
    have := congrArg Fin.val h
    simp at this ⊢
    omega
  rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_two_le_or_two_pos_of_two_le_sum C.xs (fun i => L.a i l) h2 with ⟨i, hi, ha⟩ | ⟨i1, hi1, i2, hi2, hne, ha1, ha2⟩
  · exact hdet (Matrix.det_eq_zero_of_row_eq_zero i fun k => by
      rw [hBe]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.derivative_eq_zero_of_exponent_pos L ρ l hρl i hi (by omega) _ (Or.inr ha))
  · exact hdet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.det_eq_zero_of_two_rows_supported_on_column _ (Fin.cast hn.symm l) i1 i2 hne
      (fun k hk => by rw [hBe]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.derivative_eq_zero_of_exponent_pos L ρ l hρl i1 hi1 ha1 _ (Or.inl (hc k hk)))
      (fun k hk => by rw [hBe]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.derivative_eq_zero_of_exponent_pos L ρ l hρl i2 hi2 ha2 _ (Or.inl (hc k hk))))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.DeterminantBounds
