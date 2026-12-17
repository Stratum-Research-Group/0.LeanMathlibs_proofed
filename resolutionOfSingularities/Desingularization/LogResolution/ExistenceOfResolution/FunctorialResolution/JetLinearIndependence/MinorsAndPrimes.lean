import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.NonvanishingMinors
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.MinorsAndPrimes
section

open Matrix

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.eq_zero_of_minor_not_mem {S C : Type*} [CommRing S] [Field C] (φ : S →+* C) (P : Ideal S)
    (hφ : ∀ x, φ x = 0 ↔ x ∈ P) {r n : ℕ} (M : Matrix (Fin r) (Fin n) S) (f : Fin r → Fin n)
    (hf : (M.submatrix id f).det ∉ P) (ν : Fin r → C) (hν : ∀ k, ∑ b, ν b * φ (M b k) = 0) : ν = 0 := by
  have hdet : (φ.mapMatrix (M.submatrix id f)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h => hf ((hφ _).mp h)
  refine Matrix.eq_zero_of_vecMul_eq_zero hdet ?_
  funext a
  simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id,
    Pi.zero_apply]
  exact hν (f a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.one_not_mem_prime {S : Type*} [CommRing S] (P : Ideal S) [P.IsPrime] : (1 : S) ∉ P :=
  fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.coeffs_mem_prime_of_minor_not_mem {S C : Type*} [CommRing S] [Field C] (φ : S →+* C) (P : Ideal S) [P.IsPrime]
    (hφ : ∀ x, φ x = 0 ↔ x ∈ P) {r n : ℕ} (h : Fin (r + 1) → S)
    (hI : ∀ (l : Fin (r + 1) → S) (t : S), t ∉ P → t * ∑ b, l b * h b ∈ P ^ 2 → ∀ b, l b ∈ P)
    (c : Matrix (Fin (r + 1)) (Fin n) S) (q : S) (hq : q ∈ P) (σ : Fin (r + 1) → C) (κ : C)
    (hqκ : κ = 0 → q ∈ P ^ 2)
    (hK : ∀ l : Fin (r + 1) → S, (∀ k, ∑ b, l b * c b k ∈ P) →
      ∃ t ∉ P, ∃ e, t * ∑ b, l b * h b - e * q ∈ P ^ 2)
    (hσ : ∀ (l : Fin (r + 1) → S) (t e : S), t * ∑ b, l b * h b - e * q ∈ P ^ 2 →
      φ t * ∑ b, φ (l b) * σ b = φ e * κ)
    (ν : Fin (r + 1) → C) (hν : ∀ k, ∑ b, ν b * φ (c b k) = 0) (hνσ : ∑ b, ν b * σ b = 0) : ν = 0 := by
  classical
  by_cases hmin : ∃ f : Fin (r + 1) → Fin n, StrictMono f ∧ (c.submatrix id f).det ∉ P
  · obtain ⟨f, -, hf⟩ := hmin
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.eq_zero_of_minor_not_mem φ P hφ c f hf ν hν
  have hdep : ¬ ∀ μ : Fin (r + 1) → S, (∀ i, ∑ a, μ a * c a i ∈ P) → ∀ a, μ a ∈ P :=
    fun H => hmin (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.exists_minor_not_mem_of_independent P c H)
  push Not at hdep
  obtain ⟨l, hlc, b0, hb0⟩ := hdep
  obtain ⟨t, ht, e, hte⟩ := hK l hlc
  have hsq : ∀ x : S, x ∈ P ^ 2 → t * ∑ b, l b * h b - e * q ∈ P ^ 2 → e * q - x ∈ P ^ 2 → False := by
    intro x hx h1 h2
    have h3 := Ideal.add_mem _ (Ideal.add_mem _ h1 h2) hx
    exact hb0 (hI l t ht (by simpa using h3) b0)
  have he : e ∉ P := by
    intro heP
    refine hsq (e * q) (by rw [pow_two]; exact Ideal.mul_mem_mul heP hq) hte (by simp)
  have hκ : κ ≠ 0 := by
    intro hκ0
    exact hsq (e * q) (Ideal.mul_mem_left _ _ (hqκ hκ0)) hte (by simp)
  have hmin' : ∃ f : Fin r → Fin n, StrictMono f ∧ ((c.submatrix b0.succAbove id).submatrix id f).det ∉ P := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.exists_minor_not_mem_of_independent P _ ?_
    intro μ' hμ' b'
    set l' : Fin (r + 1) → S := Fin.insertNth b0 0 μ' with hl'
    have hl'c : ∀ k, ∑ b, l' b * c b k ∈ P := by
      intro k
      rw [Fin.sum_univ_succAbove _ b0]
      simpa [l'] using hμ' k
    obtain ⟨t', ht', e', hte'⟩ := hK l' hl'c
    have hcomb : (1 : S) * ∑ b, (e' * t * l b - e * t' * l' b) * h b ∈ P ^ 2 := by
      have : (1 : S) * ∑ b, (e' * t * l b - e * t' * l' b) * h b =
          e' * (t * ∑ b, l b * h b - e * q) - e * (t' * ∑ b, l' b * h b - e' * q) := by
        simp only [one_mul, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
        have h1 : ∀ b, e' * t * l b * h b = e' * (t * (l b * h b)) := fun b => by ring
        have h2 : ∀ b, e * t' * l' b * h b = e * (t' * (l' b * h b)) := fun b => by ring
        simp only [h1, h2]
        ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hte) (Ideal.mul_mem_left _ _ hte')
    have hco := hI _ 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.one_not_mem_prime P) hcomb
    have he' : e' ∈ P := by
      have h0 := hco b0
      simp only [l', Fin.insertNth_apply_same, mul_zero, sub_zero] at h0
      rcases Ideal.IsPrime.mem_or_mem ‹_› h0 with h0 | h0
      · rcases Ideal.IsPrime.mem_or_mem ‹_› h0 with h0 | h0
        · exact h0
        · exact absurd h0 ht
      · exact absurd h0 hb0
    have h1 := hco (b0.succAbove b')
    simp only [l', Fin.insertNth_apply_succAbove] at h1
    have h2 : e * t' * μ' b' ∈ P := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_right (l (b0.succAbove b')) _ (Ideal.mul_mem_right t _ he')) h1
      simpa using this
    rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h2 | h2
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h2 | h2
      · exact absurd h2 he
      · exact absurd h2 ht'
    · exact h2
  obtain ⟨f, -, hf⟩ := hmin'
  set ρ : Fin (r + 1) → C := fun b => φ (l b) with hρ
  have hρc : ∀ k, ∑ b, ρ b * φ (c b k) = 0 := by
    intro k
    have := (hφ _).mpr (hlc k)
    simpa [ρ, map_sum, map_mul] using this
  have hφe : φ e ≠ 0 := fun h0 => he ((hφ _).mp h0)
  have hρσ : ∑ b, ρ b * σ b ≠ 0 := by
    intro h0
    have := hσ l t e hte
    rw [show (∑ b, φ (l b) * σ b) = ∑ b, ρ b * σ b from rfl, h0, mul_zero] at this
    exact mul_ne_zero hφe hκ this.symm
  have hρ0 : ρ b0 ≠ 0 := fun h0 => hb0 ((hφ _).mp h0)
  set ν' : Fin (r + 1) → C := fun b => ρ b0 * ν b - ν b0 * ρ b with hν'
  have hν'0 : ν' b0 = 0 := by simp [ν']; ring
  have hν'c : ∀ k, ∑ b, ν' b * φ (c b k) = 0 := by
    intro k
    have : ∑ b, ν' b * φ (c b k) = ρ b0 * ∑ b, ν b * φ (c b k) - ν b0 * ∑ b, ρ b * φ (c b k) := by
      simp only [ν', sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [this, hν k, hρc k]; ring
  have hsub : (fun b' => ν' (b0.succAbove b')) = 0 := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.eq_zero_of_minor_not_mem φ P hφ (c.submatrix b0.succAbove id) f hf _ ?_
    intro k
    have := hν'c k
    rw [Fin.sum_univ_succAbove _ b0, hν'0, zero_mul, zero_add] at this
    simpa using this
  have hall : ∀ b, ν' b = 0 := by
    intro b
    rcases Fin.eq_self_or_eq_succAbove b0 b with hb | ⟨b', rfl⟩
    · rw [hb]; exact hν'0
    · exact congrFun hsub b'
  have hkey : ν b0 * ∑ b, ρ b * σ b = 0 := by
    have : ν b0 * ∑ b, ρ b * σ b = ρ b0 * ∑ b, ν b * σ b := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := hall b
      simp only [ν', sub_eq_zero] at this
      rw [← mul_assoc, ← mul_assoc, this]
    rw [this, hνσ, mul_zero]
  have hb0' : ν b0 = 0 := (mul_eq_zero.mp hkey).resolve_right hρσ
  funext b
  have := hall b
  simp only [ν', hb0', zero_mul, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_left hρ0

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.MinorsAndPrimes
