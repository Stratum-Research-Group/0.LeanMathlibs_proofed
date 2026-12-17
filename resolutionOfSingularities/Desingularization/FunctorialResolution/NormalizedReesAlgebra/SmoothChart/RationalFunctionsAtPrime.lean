import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime
universe u

section

section
variable {R : Type u} [CommRing R] (𝔓 : Ideal R) [𝔓.IsPrime] (r : ℕ)

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime : Type u := FractionRing (MvPolynomial (Fin r) (Localization.AtPrime 𝔓))

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField : Localization.AtPrime 𝔓 →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r :=
  (algebraMap (MvPolynomial (Fin r) (Localization.AtPrime 𝔓)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r)).comp MvPolynomial.C

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField_injective [IsDomain (Localization.AtPrime 𝔓)] : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r) :=
  (IsFractionRing.injective (MvPolynomial (Fin r) (Localization.AtPrime 𝔓)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r)).comp
    (MvPolynomial.C_injective _ _)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime (S : Type u) [CommRing S] [Algebra S R] : S →+* Localization.AtPrime 𝔓 :=
  (algebraMap R (Localization.AtPrime 𝔓)).comp (algebraMap S R)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialSpecialization (S : Type u) [CommRing S] [Algebra S R] : MvPolynomial (Fin r) S →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r :=
  (algebraMap (MvPolynomial (Fin r) (Localization.AtPrime 𝔓)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r)).comp (MvPolynomial.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 S))

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ}

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway (A : Type u) [CommRing A] (f : A) : Type u := Localization.Away (algebraMap A (FractionRing A) f)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constant_mem_nonZeroDivisors {a : A} (ha : a ∈ nonZeroDivisors A) :
    (MvPolynomial.C a : MvPolynomial (Fin r) A) ∈ nonZeroDivisors (MvPolynomial (Fin r) A) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro p hp
  ext κ
  have := congrArg (MvPolynomial.coeff κ) hp
  rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply, mul_comm] at this
  rw [MvPolynomial.coeff_zero_apply]
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff ha).1 this

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.nonZeroDivisors_le_comap_constant : nonZeroDivisors A ≤
    (nonZeroDivisors (MvPolynomial (Fin r) A)).comap (algebraMap A (MvPolynomial (Fin r) A)) := by
  intro x hx
  rw [Submonoid.mem_comap, MvPolynomial.algebraMap_eq]
  exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constant_mem_nonZeroDivisors hx

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions (A : Type u) [CommRing A] (r : ℕ) : FractionRing A →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
  IsLocalization.map (T := nonZeroDivisors (MvPolynomial (Fin r) A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (algebraMap A (MvPolynomial (Fin r) A)) _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.nonZeroDivisors_le_comap_constant

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions_algebraMap (a : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r (algebraMap A (FractionRing A) a) = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions
  rw [IsLocalization.map_eq, IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)]

variable (f : A) {Pm : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_element_in_away (hfP : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f ∣ Pm) : IsUnit ((algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (Localization.Away Pm)).comp
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r) (algebraMap A (FractionRing A) f)) := by
  rw [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions_algebraMap]
  exact IsLocalization.Away.isUnit_of_dvd _ hfP

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway (hfP : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f ∣ Pm) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f →+* Localization.Away Pm :=
  IsLocalization.Away.lift (algebraMap A (FractionRing A) f) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_element_in_away f hfP)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_fractionRing (hfP : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f ∣ Pm) (w : FractionRing A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (algebraMap (FractionRing A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) w) = algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (Localization.Away Pm) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions A r w) :=
  IsLocalization.Away.lift_eq _ _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_algebraMap (hfP : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f ∣ Pm) (a : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) a) =
    algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (Localization.Away Pm) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) := by
  rw [IsScalarTower.algebraMap_apply A (FractionRing A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_fractionRing, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionRingToRationalFunctions_algebraMap]

variable {R : Type u} [CommRing R] [Algebra A R]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_not_mem_mul_eq_zero_of_toLocalizationAtPrime_eq_zero (ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) (𝔓 : Ideal R) [𝔓.IsPrime] {a : A} (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A a = 0) :
    ∃ t : R, t ∉ 𝔓 ∧ ι t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) a = 0 := by
  have h1 : algebraMap R (Localization.AtPrime 𝔓) (algebraMap A R a) = 0 := h
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff 𝔓.primeCompl (Localization.AtPrime 𝔓)
    (algebraMap A R a)).1 h1
  refine ⟨m.1, m.2, ?_⟩
  have := congrArg ι hm
  rwa [map_mul, AlgHom.commutes, map_zero] at this

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime_ne_zero_of_isUnit {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} (hι : Function.Injective ι) (𝔓 : Ideal R) [𝔓.IsPrime] {a : A}
    (hu : IsUnit (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) a)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A a ≠ 0 := by
  intro h
  obtain ⟨t, ht, h0⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_not_mem_mul_eq_zero_of_toLocalizationAtPrime_eq_zero f ι 𝔓 h
  have : ι t = 0 := hu.mul_left_eq_zero.1 h0
  exact ht (by rw [show t = 0 from hι (this.trans (map_zero ι).symm)]; exact 𝔓.zero_mem)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime_ne_zero_of_mem_nonZeroDivisors {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} (hι : Function.Injective ι) (𝔓 : Ideal R) [𝔓.IsPrime] {a : A}
    (ha : a ∈ nonZeroDivisors A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A a ≠ 0 := by
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime_ne_zero_of_isUnit f hι 𝔓 ?_
  rw [IsScalarTower.algebraMap_apply A (FractionRing A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f)]
  exact (IsLocalization.map_units (FractionRing A) ⟨a, ha⟩).map _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime_element_ne_zero {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} (hι : Function.Injective ι) (𝔓 : Ideal R) [𝔓.IsPrime] :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A f ≠ 0 := by
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime_ne_zero_of_isUnit f hι 𝔓 ?_
  rw [IsScalarTower.algebraMap_apply A (FractionRing A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f)]
  exact IsLocalization.Away.algebraMap_isUnit _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mem_nonZeroDivisors_of_isLocalization {R' S : Type*} [CommRing R'] [CommRing S] [Algebra R' S] (M : Submonoid R') [IsLocalization M S]
    {x : R'} (hx : x ∈ nonZeroDivisors R') : algebraMap R' S x ∈ nonZeroDivisors S :=
  IsLocalization.nonZeroDivisors_le_comap M S hx

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_mem_nonZeroDivisors_fractionRingAway {q : MvPolynomial (Fin r) A} (hq : q ∈ nonZeroDivisors (MvPolynomial (Fin r) A)) :
    MvPolynomial.map (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f)) q ∈ nonZeroDivisors (MvPolynomial (Fin r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f)) := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := Fin r) (R := A) (S := FractionRing A)
  let _ := MvPolynomial.algebraMvPolynomial (σ := Fin r) (R := FractionRing A) (S := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f)
  have h1 : MvPolynomial.map (algebraMap A (FractionRing A)) q ∈
      nonZeroDivisors (MvPolynomial (Fin r) (FractionRing A)) := by
    have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mem_nonZeroDivisors_of_isLocalization (S := MvPolynomial (Fin r) (FractionRing A))
      ((nonZeroDivisors A).map (MvPolynomial.C (σ := Fin r))) hq
    rwa [MvPolynomial.algebraMap_def] at this
  have h2 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_mem_nonZeroDivisors_of_isLocalization (S := MvPolynomial (Fin r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f))
    ((Submonoid.powers (algebraMap A (FractionRing A) f)).map (MvPolynomial.C (σ := Fin r))) h1
  rw [MvPolynomial.algebraMap_def] at h2
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f), ← MvPolynomial.map_map]
  exact h2

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_not_mem_mul_coeff_eq_zero (ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) (𝔓 : Ideal R) [𝔓.IsPrime] {p : MvPolynomial (Fin r) A}
    (h : MvPolynomial.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) p = 0) :
    ∃ t : R, t ∉ 𝔓 ∧ ∀ κ, ι t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) (p.coeff κ) = 0 := by
  classical
  have hc : ∀ κ, ∃ t : R, t ∉ 𝔓 ∧ ι t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) (p.coeff κ) = 0 := fun κ =>
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_not_mem_mul_eq_zero_of_toLocalizationAtPrime_eq_zero f ι 𝔓 (by rw [← MvPolynomial.coeff_map, h, MvPolynomial.coeff_zero_apply])
  choose t ht hte using hc
  refine ⟨∏ κ ∈ p.support, t κ, ?_, ?_⟩
  · intro hmem
    obtain ⟨κ, -, hκ⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact ht κ hκ
  · intro κ
    by_cases hκ : κ ∈ p.support
    · rw [← Finset.mul_prod_erase _ _ hκ, map_mul, mul_right_comm, hte κ, zero_mul]
    · rw [MvPolynomial.notMem_support_iff.1 hκ, map_zero, mul_zero]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_toLocalizationAtPrime_ne_zero {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} (hι : Function.Injective ι) (𝔓 : Ideal R) [𝔓.IsPrime]
    {q : MvPolynomial (Fin r) A} (hq : q ∈ nonZeroDivisors (MvPolynomial (Fin r) A)) :
    MvPolynomial.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) q ≠ 0 := by
  intro h
  obtain ⟨T, hT, hT0⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_not_mem_mul_coeff_eq_zero f ι 𝔓 h
  have hmul : MvPolynomial.C (ι T) * MvPolynomial.map (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f)) q = 0 := by
    ext κ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
    exact hT0 κ
  have hC := (mul_right_mem_nonZeroDivisors_eq_zero_iff (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_mem_nonZeroDivisors_fractionRingAway f hq)).1 hmul
  have hT' : ι T = 0 := by
    have := congrArg (MvPolynomial.coeff 0) hC
    simpa using this
  exact hT (by rw [show T = 0 from hι (hT'.trans (map_zero ι).symm)]; exact 𝔓.zero_mem)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialSpecialization_isUnit {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} (hι : Function.Injective ι) (𝔓 : Ideal R) [𝔓.IsPrime]
    [IsDomain (Localization.AtPrime 𝔓)] (q : nonZeroDivisors (MvPolynomial (Fin r) A)) :
    IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialSpecialization 𝔓 r A (q : MvPolynomial (Fin r) A)) := by
  have h := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_toLocalizationAtPrime_ne_zero f hι 𝔓 q.2
  have h2 : algebraMap (MvPolynomial (Fin r) (Localization.AtPrime 𝔓)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r)
      (MvPolynomial.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) (q : MvPolynomial (Fin r) A)) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h)
  exact isUnit_iff_ne_zero.2 h2

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} (hι : Function.Injective ι) (𝔓 : Ideal R) [𝔓.IsPrime]
    [IsDomain (Localization.AtPrime 𝔓)] : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin r) A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialSpecialization_isUnit f hι 𝔓)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization_algebraMap {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} (hι : Function.Injective ι) (𝔓 : Ideal R) [𝔓.IsPrime]
    [IsDomain (Localization.AtPrime 𝔓)] (p : MvPolynomial (Fin r) A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization f hι 𝔓 (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialSpecialization 𝔓 r A p :=
  IsLocalization.lift_eq _ _

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ} (f : A) {Pm : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hfP : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f ∣ Pm)
  {R : Type u} [CommRing R] [Algebra A R] {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} (hι : Function.Injective ι)
  (𝔓 : Ideal R) [𝔓.IsPrime] [IsDomain (Localization.AtPrime 𝔓)]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway (Pm : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : MvPolynomial (Fin r) A →+* Localization.Away Pm :=
  (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (Localization.Away Pm)).comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway_C (a : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway Pm (MvPolynomial.C a) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) a) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_algebraMap, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_mul_polynomialToAway_eq_zero {t : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} {p : MvPolynomial (Fin r) A}
    (h : ∀ κ, t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) (p.coeff κ) = 0) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP t * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway Pm p = 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun κ _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway_C f hfP, ← mul_assoc, ← map_mul, h κ, map_zero, zero_mul]

omit [IsDomain (Localization.AtPrime 𝔓)] in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway_isUnit {q : MvPolynomial (Fin r) A} (hq : q ∈ nonZeroDivisors (MvPolynomial (Fin r) A)) :
    IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway Pm q) :=
  (IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (⟨q, hq⟩ : nonZeroDivisors (MvPolynomial (Fin r) A))).map
    (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (Localization.Away Pm))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_of_fractionSpecialization_eq_zero {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization f hι 𝔓 x = 0) :
    ∃ t : R, t ∉ 𝔓 ∧ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (ι t) * algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (Localization.Away Pm) x = 0 := by
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin r) A)) x
  have hs := IsLocalization.mk'_spec (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p q
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization f hι 𝔓) hs
  rw [map_mul, h, zero_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization_algebraMap] at h1
  have h2 : MvPolynomial.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) p = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin r) (Localization.AtPrime 𝔓)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r)
      (by rw [map_zero]; exact h1.symm)
  obtain ⟨t, ht, hte⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_not_mem_mul_coeff_eq_zero f ι 𝔓 h2
  refine ⟨t, ht, ?_⟩
  have h3 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_mul_polynomialToAway_eq_zero f hfP (Pm := Pm) hte
  have h4 := congrArg (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (Localization.Away Pm)) hs
  rw [map_mul] at h4
  have hu := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway_isUnit (Pm := Pm) q.2
  apply hu.mul_left_eq_zero.1
  rw [mul_assoc]
  change _ * (_ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway Pm q) = 0
  rw [show algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (Localization.Away Pm)
      (IsLocalization.mk' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p q) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway Pm q = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToAway Pm p from h4]
  exact h3

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization_chartProduct_ne_zero (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (ι t) = 0 → t ∈ 𝔓) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization f hι 𝔓 Pm ≠ 0 := by
  intro h
  obtain ⟨t, ht, h0⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_of_fractionSpecialization_eq_zero f hfP hι 𝔓 h
  exact ht (hW t ((IsLocalization.Away.algebraMap_isUnit Pm).mul_left_eq_zero.1 h0))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (ι t) = 0 → t ∈ 𝔓) : Localization.Away Pm →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r :=
  IsLocalization.Away.lift Pm (isUnit_iff_ne_zero.2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization_chartProduct_ne_zero f hfP hι 𝔓 hW))

variable (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (ι t) = 0 → t ∈ 𝔓)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f hfP hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ x) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization f hι 𝔓 x :=
  IsLocalization.Away.lift_eq _ _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_of_awaySpecialization_eq_zero {w : Localization.Away Pm} (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f hfP hι 𝔓 hW w = 0) :
    ∃ t : R, t ∉ 𝔓 ∧ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (ι t) * w = 0 := by
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj Pm w
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f hfP hι 𝔓 hW) hx
  rw [map_mul, h, zero_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap] at h1
  obtain ⟨t, ht, h0⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_of_fractionSpecialization_eq_zero f hfP hι 𝔓 h1.symm
  refine ⟨t, ht, ?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit Pm).pow n).mul_left_eq_zero.1
  rw [mul_assoc, hx]; exact h0

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap_base (a : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f hfP hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a)) =
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A a) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap, IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization_algebraMap,
    RingHom.comp_apply, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  rfl

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_variable (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f hfP hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)) =
    algebraMap (MvPolynomial (Fin r) (Localization.AtPrime 𝔓)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r) (MvPolynomial.X D) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fractionSpecialization_algebraMap, RingHom.comp_apply, MvPolynomial.map_X]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_fieldLocalizationToAway_algebraMap (a : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f hfP hι 𝔓 hW (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) a)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A a) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap_base]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_fieldLocalizationToAway (t : R) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f hfP hι 𝔓 hW (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (ι t)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (algebraMap R _ t) := by
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (algebraMap A (FractionRing A) f) (ι t)
  obtain ⟨x, hs⟩ := IsLocalization.surj (nonZeroDivisors A) w
  set b := x.1
  set c := x.2
  have hR : t * algebraMap A R (f ^ n * c) = algebraMap A R b := by
    apply hι
    rw [map_mul, AlgHom.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply A (FractionRing A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) (f ^ n * (c : A)),
      IsScalarTower.algebraMap_apply A (FractionRing A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) b]
    simp only [map_mul, map_pow]
    rw [← mul_assoc, hw, ← map_mul, hs]
  have h1 := congrArg (fun x => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f hfP hι 𝔓 hW (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP (ι x))) hR
  have h2 := congrArg (fun x => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (algebraMap R (Localization.AtPrime 𝔓) x)) hR
  rw [map_mul ι, map_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f hfP), map_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f hfP hι 𝔓 hW), AlgHom.commutes, AlgHom.commutes,
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_fieldLocalizationToAway_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_fieldLocalizationToAway_algebraMap] at h1
  rw [map_mul (algebraMap R (Localization.AtPrime 𝔓)), map_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r)] at h2
  have hne : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ n * c)) ≠ 0 := by
    rw [map_mul, map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · exact fun h => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime_element_ne_zero f hι 𝔓 ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField_injective 𝔓 r) (h.trans (map_zero _).symm))
    · exact fun h => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime_ne_zero_of_mem_nonZeroDivisors f hι 𝔓 c.2 ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField_injective 𝔓 r) (h.trans (map_zero _).symm))
  have h2' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (algebraMap R (Localization.AtPrime 𝔓) t) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ n * c)) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A b) := h2
  exact mul_right_cancel₀ hne (h1.trans h2'.symm)

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime
