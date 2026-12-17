import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SecondOrderVanishingIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FrobeniusSecondOrderVanishing

theorem det_mem_of_sub_mul_pow_mem {R : Type*} [CommRing R] {c : ℕ} (q : ℕ) (I : Ideal R) (P v : Fin c → Fin c → R)
    (cc : Fin c → R) (hP : ∀ l k, P l k - cc k * v l k ^ q ∈ I)
    (hv : Matrix.det (Matrix.of fun l k => v l k ^ q) ∈ I) : Matrix.det (Matrix.of P) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
  have h1 : (Ideal.Quotient.mk I).mapMatrix (Matrix.of P) =
      Matrix.of fun l k => Ideal.Quotient.mk I (cc k) * Ideal.Quotient.mk I (v l k ^ q) := by
    ext l k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← map_mul]
    exact Ideal.Quotient.eq.2 (hP l k)
  have h2 : Matrix.det (Matrix.of fun l k => Ideal.Quotient.mk I (v l k ^ q)) =
      Ideal.Quotient.mk I (Matrix.det (Matrix.of fun l k => v l k ^ q)) := by
    rw [RingHom.map_det]
    rfl
  have h3 := Matrix.det_mul_row (fun k => Ideal.Quotient.mk I (cc k))
    (Matrix.of fun l k => Ideal.Quotient.mk I (v l k ^ q))
  simp only [Matrix.of_apply] at h3
  rw [h1, h3, h2, Ideal.Quotient.eq_zero_iff_mem.2 hv, mul_zero]

section

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_frobenius_eq_pow_add_mul (x : WittVector p O) :
    ∃ d : WittVector p O, WittVector.frobenius x = x ^ p + (p : WittVector p O) * d := by
  have h : WittVector.frobenius x - x ^ p ∈ Ideal.span {(p : WittVector p O)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    rw [← WittVector.constantCoeff_apply]
    rw [map_sub, map_pow, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.coeff_frobenius_charP, sub_self]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨d, by linear_combination -hd⟩

theorem det_map_pow_sub_pow_det_mem_span {c : ℕ} (M : Fin c → Fin c → WittVector p O) :
    Matrix.det (Matrix.of fun l k => M l k ^ p) - (Matrix.det (Matrix.of M)) ^ p ∈
      Ideal.span {(p : WittVector p O)} := by
  rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  rw [← WittVector.constantCoeff_apply]
  rw [map_sub, map_pow, RingHom.map_det, RingHom.map_det]
  have : WittVector.constantCoeff.mapMatrix (Matrix.of fun l k => M l k ^ p) =
      (_root_.frobenius O p).mapMatrix (WittVector.constantCoeff.mapMatrix (Matrix.of M)) := by
    ext l k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, frobenius_def, ← map_pow]
  rw [this, ← RingHom.map_det, frobenius_def, sub_self]

theorem sub_mul_pow_mem_span_pair_of_frobenius_eq (ξ a g d : WittVector p O) (hd : WittVector.frobenius ξ = ξ ^ p + (p : WittVector p O) * d)
    (hg : (p : WittVector p O) * g = WittVector.frobenius (a * ξ) - (a * ξ) ^ p) :
    g - d * a ^ p ∈ Ideal.span ({(p : WittVector p O), ξ} : Set (WittVector p O)) := by
  obtain ⟨e, he⟩ := exists_frobenius_eq_pow_add_mul a
  have hg' : g = e * ξ ^ p + a ^ p * d + p * e * d := by
    have h0 : (g - (e * ξ ^ p + a ^ p * d + p * e * d)) * (p : WittVector p O) = 0 := by
      rw [map_mul, he, hd] at hg
      linear_combination hg
    exact sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ h0)
  rw [hg']
  have hp : (p : WittVector p O) ∈ Ideal.span ({(p : WittVector p O), ξ} : Set (WittVector p O)) :=
    Ideal.subset_span (by simp)
  have hξ : ξ ∈ Ideal.span ({(p : WittVector p O), ξ} : Set (WittVector p O)) :=
    Ideal.subset_span (by simp)
  have e2 : e * ξ ^ p + a ^ p * d + p * e * d - d * a ^ p = e * ξ ^ p + p * (e * d) := by ring
  rw [e2]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hξ _ (Fact.out : p.Prime).pos))
    (Ideal.mul_mem_right _ _ hp)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FrobeniusSecondOrderVanishing
