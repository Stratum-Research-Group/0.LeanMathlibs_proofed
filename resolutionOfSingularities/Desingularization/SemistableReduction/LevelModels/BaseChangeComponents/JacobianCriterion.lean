import Mathlib

open IsLocalRing MvPolynomial
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity

theorem pderiv_mem_of_mem_sq {k : Type u} {ι : Type*} [Field k] (q : Ideal (MvPolynomial ι k)) (i : ι)
    {z : MvPolynomial ι k} (hz : z ∈ q ^ 2) : pderiv i z ∈ q := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ hb)
  · rw [map_add]
    exact q.add_mem ha hb

theorem mem_of_sum_mul_mem_sq_of_det_jacobian_notMem {k : Type u} {ι σ : Type*} [Field k] [Fintype σ] [DecidableEq σ] (q : Ideal (MvPolynomial ι k)) [q.IsPrime]
    (f : σ → MvPolynomial ι k) (hf : ∀ j, f j ∈ q) (m : σ → ι)
    (hdet : (Matrix.of fun i j => pderiv (m i) (f j)).det ∉ q)
    (b : σ → MvPolynomial ι k) (h : ∑ j, b j * f j ∈ q ^ 2) : ∀ j, b j ∈ q := by
  have h1 : ∀ i, ∑ j, pderiv (m i) (f j) * b j ∈ q := by
    intro i
    have h2 := pderiv_mem_of_mem_sq q (m i) h
    rw [map_sum] at h2
    have h3 : ∑ j, pderiv (m i) (b j * f j) = ∑ j, pderiv (m i) (f j) * b j + ∑ j, f j * pderiv (m i) (b j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [h3] at h2
    exact (q.add_mem_iff_left (q.sum_mem fun j _ => q.mul_mem_right _ (hf j))).1 h2
  set A : Matrix σ σ (MvPolynomial ι k) := Matrix.of fun i j => pderiv (m i) (f j) with hA
  have hd : ((Ideal.Quotient.mk q).mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h0 => hdet (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hv : ((Ideal.Quotient.mk q).mapMatrix A).mulVec (fun j => Ideal.Quotient.mk q (b j)) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.zero_apply]
    rw [← Ideal.Quotient.eq_zero_iff_mem.2 (h1 i), map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl
  have := Matrix.eq_zero_of_mulVec_eq_zero hd hv
  intro j
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun this j)

theorem mem_maximalIdeal_of_sum_mul_mem_sq_of_det_notMem {k : Type u} {ι σ : Type*} [Field k] [Fintype σ] [DecidableEq σ] (q : Ideal (MvPolynomial ι k)) [q.IsPrime]
    (f : σ → MvPolynomial ι k) (hf : ∀ j, f j ∈ q) (m : σ → ι)
    (hdet : (Matrix.of fun i j => pderiv (m i) (f j)).det ∉ q)
    (a : σ → Localization.AtPrime q)
    (h : ∑ j, a j * algebraMap _ (Localization.AtPrime q) (f j) ∈ maximalIdeal (Localization.AtPrime q) ^ 2) :
    ∀ j, a j ∈ maximalIdeal (Localization.AtPrime q) := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples q.primeCompl Finset.univ a
  choose b hb using fun j => hs j (Finset.mem_univ j)
  have h1 : algebraMap _ (Localization.AtPrime q) (∑ j, b j * f j) ∈ (q ^ 2).map (algebraMap _ (Localization.AtPrime q)) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    have : algebraMap _ (Localization.AtPrime q) (∑ j, b j * f j) =
        algebraMap _ (Localization.AtPrime q) (s : MvPolynomial ι k) * ∑ j, a j * algebraMap _ (Localization.AtPrime q) (f j) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hb j, Algebra.smul_def]
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ h
  rw [IsLocalization.mem_map_algebraMap_iff q.primeCompl] at h1
  obtain ⟨⟨z, t⟩, hzt⟩ := h1
  rw [← map_mul] at hzt
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).1 hzt
  have h2 : ∑ j, ((c : MvPolynomial ι k) * t * b j) * f j ∈ q ^ 2 := by
    have : ∑ j, ((c : MvPolynomial ι k) * t * b j) * f j = c * ((∑ j, b j * f j) * t) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hc]
    exact Ideal.mul_mem_left _ _ z.2
  intro j
  have h3 := mem_of_sum_mul_mem_sq_of_det_jacobian_notMem q f hf m hdet _ h2 j
  have h4 : b j ∈ q := by
    rcases (‹q.IsPrime›.mem_or_mem h3) with h5 | h5
    · rcases (‹q.IsPrime›.mem_or_mem h5) with h6 | h6
      · exact absurd h6 c.2
      · exact absurd h6 t.2
    · exact h5
  have h5 : algebraMap _ (Localization.AtPrime q) (b j) ∈ maximalIdeal (Localization.AtPrime q) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 h4
  rw [hb j, Algebra.smul_def] at h5
  rcases (maximalIdeal.isMaximal _).isPrime.mem_or_mem h5 with h6 | h6
  · exact absurd ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).1 h6) s.2
  · exact h6

end Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity
