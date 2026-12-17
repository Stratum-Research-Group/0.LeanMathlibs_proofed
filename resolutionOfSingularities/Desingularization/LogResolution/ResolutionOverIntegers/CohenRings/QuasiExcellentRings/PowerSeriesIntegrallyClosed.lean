import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.FrobeniusFinitePowerSeries
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.PowerSeriesIntegrallyClosed
open PowerSeries

theorem exists_algebraMap_eq_of_forall_mul_pow {R K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] {x : K} {c : R} (hc : c ≠ 0)
    (h : ∀ n : ℕ, ∃ r : R, algebraMap R K r = algebraMap R K c * x ^ n) :
    ∃ y : R, algebraMap R K y = x := by
  have hc' : algebraMap R K c ≠ 0 := by
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  set M : Submodule R K := Submodule.span R {(algebraMap R K c)⁻¹}
  have hMfg : M.FG := ⟨{(algebraMap R K c)⁻¹}, by simp [M]⟩
  have : IsNoetherian R M := isNoetherian_of_fg_of_noetherian M hMfg
  have hle : (Algebra.adjoin R {x}).toSubmodule ≤ M := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    rintro _ hz
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    obtain ⟨r, hr⟩ := h n
    have : x ^ n = r • (algebraMap R K c)⁻¹ := by
      rw [Algebra.smul_def, hr, mul_comm (algebraMap R K c), mul_assoc, mul_inv_cancel₀ hc', mul_one]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hint : IsIntegral R x :=
    IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) x (Algebra.subset_adjoin rfl)
  exact (isIntegrallyClosed_iff K).mp inferInstance hint

theorem dvd_of_forall_pow_dvd_mul_pow {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {a b d : R} (hb : b ≠ 0) (hd : d ≠ 0) (h : ∀ n : ℕ, b ^ n ∣ d * a ^ n) : b ∣ a := by
  let K := FractionRing R
  have hbm : b ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hb
  set x : K := IsLocalization.mk' K a ⟨b, hbm⟩
  have hx : x * algebraMap R K b = algebraMap R K a := IsLocalization.mk'_spec K a ⟨b, hbm⟩
  have hb' : algebraMap R K b ≠ 0 := by rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  obtain ⟨y, hy⟩ := exists_algebraMap_eq_of_forall_mul_pow (K := K) hd (x := x) (fun n => by
    obtain ⟨e, he⟩ := h n
    refine ⟨e, ?_⟩
    have h1 := congrArg (algebraMap R K) he
    simp only [map_mul, map_pow, ← hx, mul_pow] at h1
    have h2 : (algebraMap R K b) ^ n ≠ 0 := pow_ne_zero _ hb'
    apply mul_left_cancel₀ h2
    rw [← h1]; ring)
  refine ⟨y, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hy, mul_comm, hx]

theorem mem_range_map_of_forall_mul_pow_mem {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] (f : K⟦X⟧) (d : A⟦X⟧) (hd : d ≠ 0)
    (h : ∀ n : ℕ, map (algebraMap A K) d * f ^ n ∈ (map (algebraMap A K)).range) :
    f ∈ (map (algebraMap A K)).range := by
  set φ := algebraMap A K with hφ
  have hinj : Function.Injective (map φ) := map_injective φ (IsFractionRing.injective A K)
  classical
  have key : ∀ k, ∃ a : A, φ a = coeff k f := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    choose! g hg using ih
    let p : A⟦X⟧ := mk fun i => if i < k then g i else 0
    set f' := f - map φ p with hf'
    have hf'0 : ∀ i, i < k → coeff i f' = 0 := by
      intro i hi; simp [f', p, coeff_map, coeff_mk, hi, hg i hi]
    have hf'k : coeff k f' = coeff k f := by simp [f', p, coeff_map, coeff_mk]
    obtain ⟨H, hH⟩ := X_pow_dvd_iff.mpr hf'0
    set D := map φ d with hDdef
    have hD : D ≠ 0 := fun h0 => hd (hinj (by rw [← hDdef, h0, map_zero]))
    have hex : ∃ i, coeff i D ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hD (ext fun i => by simpa using hne i)
    obtain ⟨D', hD'⟩ := X_pow_dvd_iff.mpr (fun i (hi : i < Nat.find hex) => by
      have := Nat.find_min hex hi
      push Not at this
      exact this)
    set m := Nat.find hex
    have hDm : coeff m D = constantCoeff D' := by
      rw [hD', ← coeff_zero_eq_constantCoeff_apply]
      simpa using coeff_X_pow_mul D' m 0
    have hDm' : coeff m D = φ (coeff m d) := by rw [hDdef, coeff_map]
    have hc : coeff m d ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      exact this (by rw [hDm', h0, map_zero])
    have hHk : constantCoeff H = coeff k f := by
      rw [← hf'k, hH, ← coeff_zero_eq_constantCoeff_apply]
      simpa using (coeff_X_pow_mul H k 0).symm
    have hq : map φ p ∈ (map φ).range := ⟨p, rfl⟩
    have hmem : ∀ n, D * f' ^ n ∈ (map φ).range := by
      intro n
      rw [hf', sub_eq_add_neg, add_pow, Finset.mul_sum]
      refine Subring.sum_mem _ fun i _ => ?_
      have : D * (f ^ i * (-map φ p) ^ (n - i) * (n.choose i : K⟦X⟧)) =
          (D * f ^ i) * ((-map φ p) ^ (n - i) * (n.choose i : K⟦X⟧)) := by ring
      rw [this]
      exact Subring.mul_mem _ (h i) (Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ hq) _)
        (natCast_mem _ _))
    refine exists_algebraMap_eq_of_forall_mul_pow hc (fun n => ?_)
    obtain ⟨e, he⟩ := hmem n
    refine ⟨coeff (m + k * n) e, ?_⟩
    have h1 : D * f' ^ n = X ^ (m + k * n) * (D' * H ^ n) := by
      rw [hD', hH, pow_add, pow_mul]; ring
    rw [← coeff_map, he, h1, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hHk, ← hDm, hDm']
  choose a ha using key
  exact ⟨mk a, ext fun k => by rw [coeff_map, coeff_mk, ha]⟩

theorem powerSeries_dvd_of_forall_pow_dvd_mul_pow {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    {a b d : A⟦X⟧} (hb : b ≠ 0) (hd : d ≠ 0) (h : ∀ n : ℕ, b ^ n ∣ d * a ^ n) : b ∣ a := by
  let K := FractionRing A
  set φ := algebraMap A K
  have hinj : Function.Injective (map φ) := map_injective φ (IsFractionRing.injective A K)
  have hb' : map φ b ≠ 0 := fun h0 => hb (hinj (by rw [h0, map_zero]))
  have hd' : map φ d ≠ 0 := fun h0 => hd (hinj (by rw [h0, map_zero]))
  obtain ⟨f, hf⟩ := dvd_of_forall_pow_dvd_mul_pow hb' hd' (fun n => by
    obtain ⟨e, he⟩ := h n
    exact ⟨map φ e, by simpa only [map_mul, map_pow] using congrArg (map φ) he⟩)
  have hmem : ∀ n, map φ d * f ^ n ∈ (map φ).range := by
    intro n
    obtain ⟨e, he⟩ := h n
    refine ⟨e, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero n hb')
    have h2 := congrArg (map φ) he
    simp only [map_mul, map_pow, hf] at h2
    rw [← h2]; ring
  obtain ⟨g, hg⟩ := mem_range_map_of_forall_mul_pow_mem f d hd hmem
  exact ⟨g, hinj (by rw [map_mul, hg]; exact hf)⟩

theorem isIntegrallyClosed_powerSeries (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] : IsIntegrallyClosed A⟦X⟧ := by
  let L := FractionRing A⟦X⟧
  refine (isIntegrallyClosed_iff L).mpr fun {x} hx => ?_
  obtain ⟨d, hdS, hd⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors A⟦X⟧)
    (P := L) hx.fg_adjoin_singleton
  have hpow : ∀ n : ℕ, ∃ c : A⟦X⟧, algebraMap A⟦X⟧ L c = algebraMap A⟦X⟧ L d * x ^ n := by
    intro n
    have hm : x ^ n ∈ Subalgebra.toSubmodule (Algebra.adjoin A⟦X⟧ {x}) :=
      Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) n
    obtain ⟨c, hc⟩ := hd _ hm
    exact ⟨c, by rw [hc, Algebra.smul_def]⟩
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A⟦X⟧) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hdS
  have hspec := IsLocalization.mk'_spec L a ⟨b, hb⟩
  have hdiv : ∀ n : ℕ, b ^ n ∣ d * a ^ n := by
    intro n
    obtain ⟨c, hc⟩ := hpow n
    refine ⟨c, IsFractionRing.injective A⟦X⟧ L ?_⟩
    rw [map_mul, map_mul, hc, map_pow, map_pow, ← hspec]
    ring
  obtain ⟨g, rfl⟩ := powerSeries_dvd_of_forall_pow_dvd_mul_pow hb0 hd0 hdiv
  refine ⟨g, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, map_mul, mul_comm]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.PowerSeriesIntegrallyClosed

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem powerSeriesIntegrallyClosed : PowerSeriesIntegrallyClosed.{u} := fun A _ _ _ _ =>
  PowerSeriesIntegrallyClosed.isIntegrallyClosed_powerSeries A

theorem mvPowerSeriesIntegrallyClosed : MvPowerSeriesIntegrallyClosed.{u} := mvPowerSeriesIntegrallyClosed_of_powerSeriesIntegrallyClosed powerSeriesIntegrallyClosed

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
