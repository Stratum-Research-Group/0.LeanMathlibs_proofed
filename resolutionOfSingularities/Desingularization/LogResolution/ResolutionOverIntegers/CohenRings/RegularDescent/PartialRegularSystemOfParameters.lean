import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open IsLocalRing MvPolynomial

universe u v

variable {κ : Type u} [Field κ] {σ : Type v}

theorem pderiv_mem_of_mem_sq (z : Ideal (MvPolynomial σ κ)) (k : σ) {y : MvPolynomial σ κ}
    (hy : y ∈ z ^ 2) : pderiv k y ∈ z := by
  rw [pow_two] at hy
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact z.add_mem (z.mul_mem_right _ ha) (z.mul_mem_right _ hb)
  · rw [map_add]; exact z.add_mem ha hb

theorem isPartRegularSystemOfParameters_X (z : Ideal (MvPolynomial σ κ)) [z.IsPrime] {n : ℕ} (ι : Fin n → σ)
    (hι : Function.Injective ι) (hz : ∀ i, X (ι i) ∈ z) :
    FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun i => algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (X (ι i))) := by
  classical
  set B := Localization.AtPrime z
  refine ⟨fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff B z _).mpr (hz i), ?_⟩
  intro c hc j
  obtain ⟨⟨S, hS⟩, hb⟩ := IsLocalization.exist_integer_multiples z.primeCompl (Finset.univ : Finset (Fin n)) c
  choose b hb' using fun i => hb i (Finset.mem_univ i)
  have hcS : ∀ i, algebraMap (MvPolynomial σ κ) B S * c i = algebraMap (MvPolynomial σ κ) B (b i) := fun i => by
    rw [hb' i]; exact (Algebra.smul_def _ _).symm
  have hsum : algebraMap (MvPolynomial σ κ) B (∑ i, b i * X (ι i)) ∈ (z ^ 2).map (algebraMap (MvPolynomial σ κ) B) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    have : algebraMap (MvPolynomial σ κ) B (∑ i, b i * X (ι i)) = algebraMap (MvPolynomial σ κ) B S * ∑ i, c i * algebraMap (MvPolynomial σ κ) B (X (ι i)) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hcS i, mul_assoc]
    rw [this]; exact Ideal.mul_mem_left _ _ hc
  obtain ⟨⟨y, t⟩, hyt⟩ := (IsLocalization.mem_map_algebraMap_iff z.primeCompl B).mp hsum
  rw [← map_mul] at hyt
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists z.primeCompl B).mp hyt
  have hmem : (u.1 * t.1) * ∑ i, b i * X (ι i) ∈ z ^ 2 := by
    have : (u.1 * t.1) * ∑ i, b i * X (ι i) = u.1 * y.1 := by rw [← hu]; ring
    rw [this]; exact Ideal.mul_mem_left _ _ y.2
  have hd := pderiv_mem_of_mem_sq z (ι j) hmem
  set w : MvPolynomial σ κ := u.1 * t.1
  have hw : w ∉ z := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim u.2 t.2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sum] at hd
  have hterm : ∀ i, pderiv (ι j) (b i * X (ι i)) = pderiv (ι j) (b i) * X (ι i) +
      b i * (if i = j then 1 else 0) := fun i => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have : ι j ≠ ι i := fun h => hij (hι h).symm
      simp [this, hij]; ring
  simp only [hterm, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hd
  have h1 : w * ∑ i, pderiv (ι j) (b i) * X (ι i) ∈ z :=
    z.mul_mem_left _ (z.sum_mem fun i _ => z.mul_mem_left _ (hz i))
  have h2 : (∑ i, b i * X (ι i)) * pderiv (ι j) w ∈ z :=
    z.mul_mem_right _ (z.sum_mem fun i _ => z.mul_mem_left _ (hz i))
  have h3 : w * b j ∈ z := by
    have := z.sub_mem (z.sub_mem hd h2) h1
    rw [mul_add] at this
    convert this using 1; ring
  have hbj : b j ∈ z := ((Ideal.IsPrime.mem_or_mem ‹_› h3).resolve_left hw)
  have hbm : algebraMap (MvPolynomial σ κ) B (b j) ∈ maximalIdeal B :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff B z _).mpr hbj
  rw [← hcS j] at hbm
  have hSu : IsUnit (algebraMap (MvPolynomial σ κ) B S) := IsLocalization.map_units B ⟨S, hS⟩
  exact (Ideal.IsPrime.mem_or_mem inferInstance hbm).resolve_left
    (fun h => (maximalIdeal.isMaximal B).ne_top (Ideal.eq_top_of_isUnit_mem _ h hSu))

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
