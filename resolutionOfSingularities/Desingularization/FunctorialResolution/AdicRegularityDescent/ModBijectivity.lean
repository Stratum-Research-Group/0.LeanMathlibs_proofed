import Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BlowupCharts
namespace Desingularization.FunctorialResolution.AdicRegularityDescent

open Desingularization.FunctorialResolution.FormalTubes.AdicApproximation

variable {S S' : Type*} [CommRing S] [CommRing S']

theorem modBijective_mvPolynomialMap {σ : Type*} (f : S →+* S') (t : S) (n : ℕ) (h : BijectiveModPower f t n) :
    BijectiveModPower (MvPolynomial.map f : MvPolynomial σ S →+* MvPolynomial σ S') (MvPolynomial.C t) n := by
  classical
  unfold BijectiveModPower at h ⊢
  choose g hg using h.1
  simp only [MvPolynomial.map_C, ← MvPolynomial.C_pow, Ideal.mem_span_singleton,
    MvPolynomial.C_dvd_iff_dvd_coeff, MvPolynomial.coeff_sub, MvPolynomial.coeff_map]
  refine ⟨fun Q => ⟨∑ d ∈ Q.support, MvPolynomial.monomial d (g (Q.coeff d)), fun d => ?_⟩,
    fun P hP d => ?_⟩
  · rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with hd
    · exact Ideal.mem_span_singleton.mp (hg _)
    · have h0 : Q.coeff d = 0 := by simpa using hd
      simp [h0]
  · exact Ideal.mem_span_singleton.mp (h.2 _ (Ideal.mem_span_singleton.mpr (hP d)))

theorem modBijective_awayMap (f : S →+* S') (t s : S) (R R' : Type*) [CommRing R] [CommRing R'] [Algebra S R]
    [Algebra S' R'] [IsLocalization.Away s R] [IsLocalization.Away (f s) R'] (n : ℕ) (h : BijectiveModPower f t n) :
    BijectiveModPower (IsLocalization.Away.map R R' f s) (algebraMap S R t) n := by
  classical
  unfold BijectiveModPower at h ⊢
  have hφ : ∀ a : S, IsLocalization.Away.map R R' f s (algebraMap S R a) = algebraMap S' R' (f a) :=
    fun a => IsLocalization.map_eq _ a
  have hsu : IsUnit (algebraMap S R s) :=
    IsLocalization.map_units R (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)
  simp only [hφ t]
  refine ⟨fun y => ?_, fun x hx0 => ?_⟩
  · obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (f s)) y
    have e1 : y * algebraMap S' R' (f s) ^ m = algebraMap S' R' b := by
      simpa only [map_pow] using hb
    obtain ⟨a, ha⟩ := h.1 b
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨w, hw⟩ := (hsu.pow m).exists_right_inv
    have e2 : algebraMap S' R' (f s) ^ m * IsLocalization.Away.map R R' f s w = 1 := by
      have := congrArg (IsLocalization.Away.map R R' f s) hw
      simp only [map_mul, map_pow, hφ, map_one] at this
      exact this
    have e3 : algebraMap S' R' c * algebraMap S' R' (f t) ^ n =
        algebraMap S' R' b - algebraMap S' R' (f a) := by
      have := congrArg (algebraMap S' R') hc
      simp only [map_mul, map_pow, map_sub] at this
      exact this
    refine ⟨algebraMap S R a * w, Ideal.mem_span_singleton'.mpr
      ⟨algebraMap S' R' c * IsLocalization.Away.map R R' f s w, ?_⟩⟩
    rw [map_mul, hφ]
    linear_combination (IsLocalization.Away.map R R' f s w) * e3 + y * e2 -
      (IsLocalization.Away.map R R' f s w) * e1
  · obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers s) x
    have hx' : x * algebraMap S R s ^ m = algebraMap S R a := by simpa only [map_pow] using hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hx0
    obtain ⟨⟨c, ⟨_, j, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers (f s)) z
    have hz' : z * algebraMap S' R' (f s) ^ j = algebraMap S' R' c := by
      simpa only [map_pow] using hc
    have hφx : IsLocalization.Away.map R R' f s x * algebraMap S' R' (f s) ^ m =
        algebraMap S' R' (f a) := by
      have := congrArg (IsLocalization.Away.map R R' f s) hx'
      simp only [map_mul, map_pow, hφ] at this
      exact this
    have E : algebraMap S' R' (f a * f s ^ j) = algebraMap S' R' (c * f t ^ n * f s ^ m) := by
      simp only [map_mul, map_pow]
      linear_combination (-(algebraMap S' R' (f s) ^ j)) * hφx -
        (algebraMap S' R' (f s) ^ m * algebraMap S' R' (f s) ^ j) * hz +
        (algebraMap S' R' (f t) ^ n * algebraMap S' R' (f s) ^ m) * hz'
    obtain ⟨⟨_, ⟨l, rfl⟩⟩, hl⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (f s)) R').mp E
    have hl' : f s ^ l * (f a * f s ^ j) = f s ^ l * (c * f t ^ n * f s ^ m) := hl
    have hmem : f (s ^ l * s ^ j * a) ∈ Ideal.span {f t ^ n} := by
      refine Ideal.mem_span_singleton'.mpr ⟨c * f s ^ l * f s ^ m, ?_⟩
      simp only [map_mul, map_pow]
      linear_combination (-1 : S') * hl'
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (h.2 _ hmem)
    have he' : algebraMap S R e * algebraMap S R t ^ n =
        algebraMap S R s ^ l * algebraMap S R s ^ j * algebraMap S R a := by
      have := congrArg (algebraMap S R) he
      simp only [map_mul, map_pow] at this
      exact this
    obtain ⟨w, hw⟩ := (((hsu.pow m).mul (hsu.pow l)).mul (hsu.pow j)).exists_right_inv
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap S R e * w, ?_⟩
    linear_combination w * he' - (algebraMap S R s ^ l * algebraMap S R s ^ j * w) * hx' + x * hw

theorem map_comap_eq_of_approx (f : S →+* S') (t : S) (k : ℕ) (hs : ∀ y : S', ∃ a : S, y - f a ∈ Ideal.span {f t ^ k})
    (J' : Ideal S') (hJ : f t ^ k ∈ J') : (J'.comap f).map f = J' := by
  apply le_antisymm Ideal.map_comap_le
  intro y hy
  obtain ⟨a, ha⟩ := hs y
  have htk : t ^ k ∈ J'.comap f := by
    rw [Ideal.mem_comap, map_pow]
    exact hJ
  have hz : y - f a ∈ (J'.comap f).map f := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
    rw [← hc]
    refine Ideal.mul_mem_left _ c ?_
    have := Ideal.mem_map_of_mem f htk
    rwa [map_pow] at this
  have hfa : f a ∈ J' := by
    have h1 : y - f a ∈ J' := (Ideal.span_singleton_le_iff_mem _).mpr hJ ha
    have h2 := J'.sub_mem hy h1
    rwa [sub_sub_cancel] at h2
  have h3 : f a ∈ (J'.comap f).map f := Ideal.mem_map_of_mem f (Ideal.mem_comap.mpr hfa)
  have h4 := Ideal.add_mem _ hz h3
  rwa [sub_add_cancel] at h4

theorem algebraMap_mem_nonZeroDivisors_of_isLocalization {R : Type*} [CommRing R] (M : Submonoid S) [Algebra S R] [IsLocalization M R] {x : S}
    (hx : x ∈ nonZeroDivisors S) : algebraMap S R x ∈ nonZeroDivisors R := by
  have key : ∀ z : R, z * algebraMap S R x = 0 → z = 0 := by
    intro z hz
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    have h1 : algebraMap S R (a * x) = 0 := by
      rw [map_mul, ← IsLocalization.mk'_spec R a m, mul_right_comm, hz, zero_mul]
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff M R _).mp h1
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨c, ?_⟩
    rw [← mul_assoc] at hc
    exact (mem_nonZeroDivisors_iff.mp hx).2 _ hc
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩

end Desingularization.FunctorialResolution.AdicRegularityDescent
