import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.GaussNorms
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.PolynomialDivisibility
section

open NNReal

variable {K : Type*} [CommRing K] [IsDomain K] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.RankOneNorm K) {n : ℕ}

include V in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.mvPolynomial_dvd_of_forall_mul_pow_eq {p q c : MvPolynomial (Fin n) K} (hq : q ≠ 0) (hc : c ≠ 0)
    (h : ∀ k : ℕ, ∃ w, c * p ^ k = q ^ k * w) : ∃ t, p = q * t := by
  classical
  by_cases hp : p = 0
  · exact ⟨0, by rw [hp, mul_zero]⟩
  let L := FractionRing K
  let φ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L := MvPolynomial.map (algebraMap K L)
  have hφ : Function.Injective φ := MvPolynomial.map_injective _ (IsFractionRing.injective K L)
  have hne : ∀ {x}, x ≠ 0 → φ x ≠ 0 := fun {x} hx h0 => hx (hφ (by rw [h0, map_zero]))
  obtain ⟨p', q', g, hrel, hpg, hqg⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' (φ p) (φ q) (hne hq)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hqg
    exact hne hq hqg.symm
  have hdivk : ∀ k : ℕ, q' ^ k ∣ φ c := by
    intro k
    obtain ⟨w, hw⟩ := h k
    have h1 := congrArg φ hw
    rw [map_mul, map_pow, map_mul, map_pow, ← hpg, ← hqg, mul_pow, mul_pow] at h1
    have e : g ^ k * (φ c * p' ^ k) = g ^ k * (q' ^ k * φ w) := by
      calc g ^ k * (φ c * p' ^ k) = φ c * (g ^ k * p' ^ k) := by ring
        _ = g ^ k * q' ^ k * φ w := h1
        _ = g ^ k * (q' ^ k * φ w) := by ring
    have hd : q' ^ k ∣ φ c * p' ^ k := ⟨φ w, mul_left_cancel₀ (pow_ne_zero k hg0) e⟩
    exact (hrel.symm.pow_left.pow_right).dvd_of_dvd_mul_right hd
  have hu : IsUnit q' := by
    by_contra hnu
    obtain ⟨N, hN⟩ := FiniteMultiplicity.of_not_isUnit hnu (hne hc)
    exact hN (hdivk (N + 1))
  obtain ⟨u, hu'⟩ := hu
  set T := (↑u⁻¹ : MvPolynomial (Fin n) L) * p' with hT_def
  have hpT : φ p = φ q * T := by
    rw [← hpg, ← hqg, ← hu', hT_def, mul_assoc, ← mul_assoc (↑u : MvPolynomial (Fin n) L),
      Units.mul_inv, one_mul]
  have hcT : ∀ k : ℕ, ∃ w, φ c * T ^ k = φ w := by
    intro k
    obtain ⟨w, hw⟩ := h k
    refine ⟨w, mul_left_cancel₀ (pow_ne_zero k (hne hq)) ?_⟩
    have h1 := congrArg φ hw
    rw [map_mul, map_pow, map_mul, map_pow, hpT, mul_pow] at h1
    calc φ q ^ k * (φ c * T ^ k) = φ c * (φ q ^ k * T ^ k) := by ring
      _ = φ q ^ k * φ w := h1
  have hT0' : T ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpT
    exact hne hp hpT
  obtain ⟨⟨δ, hδ⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K)
    (T.support.image fun β => T.coeff β)
  have hδ0 : δ ≠ 0 := nonZeroDivisors.ne_zero hδ
  have hint' : ∀ y : L, ∃ z : K, (y ∈ T.support.image fun β => T.coeff β) ∨ y = 0 →
      algebraMap K L z = δ • y := by
    intro y
    by_cases hy : y ∈ T.support.image fun β => T.coeff β
    · obtain ⟨z, hz⟩ := hint y hy
      exact ⟨z, fun _ => hz⟩
    · refine ⟨0, fun h' => ?_⟩
      rcases h' with h' | h'
      · exact absurd h' hy
      · rw [h', smul_zero, map_zero]
  choose z hz using hint'
  have hz0 : z 0 = 0 :=
    IsFractionRing.injective K L (by rw [hz 0 (Or.inr rfl), smul_zero, map_zero])
  obtain ⟨T0, hT0c⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_map_coeff z hz0 T
  have hzc : ∀ β, algebraMap K L (T0.coeff β) = algebraMap K L δ * T.coeff β := by
    intro β
    rw [hT0c, ← Algebra.smul_def]
    by_cases hβ : β ∈ T.support
    · exact hz _ (Or.inl (Finset.mem_image_of_mem _ hβ))
    · rw [MvPolynomial.notMem_support_iff.1 hβ]
      exact hz 0 (Or.inr rfl)
  have hT0 : φ T0 = MvPolynomial.C (algebraMap K L δ) * T := by
    ext β
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, hzc]
  have hT0ne : T0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hT0
    exact mul_ne_zero (by
      rw [Ne, MvPolynomial.C_eq_zero]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hδ) hT0' hT0.symm
  have hk : ∀ k : ℕ, ∃ w, c * T0 ^ k = MvPolynomial.C (δ ^ k) * w := by
    intro k
    obtain ⟨w, hw⟩ := hcT k
    refine ⟨w, hφ ?_⟩
    calc φ (c * T0 ^ k) = MvPolynomial.C (algebraMap K L δ) ^ k * (φ c * T ^ k) := by
          rw [map_mul, map_pow, hT0]; ring
      _ = φ (MvPolynomial.C (δ ^ k) * w) := by
          rw [hw, map_mul, MvPolynomial.map_C, map_pow, map_pow]
  have hbound : ∀ k : ℕ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V c : ℝ) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V T0 : ℝ) ^ k ≤ (V.value δ : ℝ) ^ k := by
    intro k
    obtain ⟨w, hw⟩ := hk k
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm_mul_gaussNorm_pow_le V hc hT0ne k
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V (MvPolynomial.C (δ ^ k) * w) ≤ V.value δ ^ k := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm_le V fun β => by
      rw [MvPolynomial.coeff_C_mul, V.value_mul, V.value_pow]
      exact mul_le_of_le_one_right zero_le (V.value_le_one _)
    rw [hw] at h1
    exact_mod_cast le_trans h1 h2
  have hGT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V T0 ≤ V.value δ := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_of_forall_mul_pow_le_pow _ _ _ (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm_pos V hc)
      (by exact_mod_cast V.value_pos hδ0) hbound
    exact_mod_cast this
  have hdivc : ∀ β, ∃ y, T0.coeff β = δ * y :=
    fun β => V.dvd_of_value_le _ _ (le_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.value_coeff_le_gaussNorm V T0 β) hGT)
  let hy : K → K := fun x => if hx : ∃ y, x = δ * y then Classical.choose hx else 0
  have hy0 : hy 0 = 0 := by
    have hx : ∃ y, (0 : K) = δ * y := ⟨0, by rw [mul_zero]⟩
    simp only [hy, dif_pos hx]
    exact ((mul_eq_zero.1 (Classical.choose_spec hx).symm).resolve_left hδ0)
  obtain ⟨T1, hT1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_map_coeff hy hy0 T0
  have hT01 : T0 = MvPolynomial.C δ * T1 := by
    ext β
    rw [MvPolynomial.coeff_C_mul, hT1]
    simp only [hy, dif_pos (hdivc β)]
    exact Classical.choose_spec (hdivc β)
  refine ⟨T1, hφ ?_⟩
  have hTT1 : T = φ T1 := by
    apply mul_left_cancel₀ (show MvPolynomial.C (algebraMap K L δ) ≠ 0 by
      rw [Ne, MvPolynomial.C_eq_zero]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hδ)
    rw [← hT0, hT01, map_mul, MvPolynomial.map_C]
  rw [hpT, hTT1, map_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.PolynomialDivisibility
