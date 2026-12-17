import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.LocalizationsOfSmoothAlgebras
open TensorProduct

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.eq_zero_or_one_of_idempotent_of_isLocalRing {C : Type*} [CommRing C] [IsLocalRing C] {c : C} (h : c * c = c) : c = 0 ∨ c = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with hu | hu
  · right
    have h0 : c * (c - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    exact sub_eq_zero.mp ((hu.mul_right_eq_zero).mp h0)
  · left
    have h0 : (1 - c) * c = 0 := by rw [sub_mul, h, one_mul, sub_self]
    exact (hu.mul_right_eq_zero).mp h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isField_of_isArtinianRing_of_reduced {L : Type*} [CommRing L] [Nontrivial L] [IsArtinianRing L] [IsReduced L]
    (H : ∀ e : L, e * e = e → e = 0 ∨ e = 1) : IsField L := by
  classical
  have : IsLocalRing L := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal L
    refine IsLocalRing.of_unique_max_ideal ⟨m, hm, fun n hn => ?_⟩
    by_contra hne
    let φ := IsArtinianRing.equivPi L
    let i : MaximalSpectrum L := ⟨m, hm⟩
    let j : MaximalSpectrum L := ⟨n, hn⟩
    have hij : i ≠ j := fun h => hne (congrArg MaximalSpectrum.asIdeal h).symm
    let e : L := φ.symm (Pi.single i 1)
    have he : e * e = e := by
      apply φ.injective
      simp only [e, map_mul, AlgEquiv.apply_symm_apply]
      rw [← Pi.single_mul, one_mul]
    have hi1 : (1 : L ⧸ i.asIdeal) ≠ 0 := by
      have : i.asIdeal.IsMaximal := i.2
      exact one_ne_zero
    have hj1 : (1 : L ⧸ j.asIdeal) ≠ 0 := by
      have : j.asIdeal.IsMaximal := j.2
      exact one_ne_zero
    rcases H e he with h0 | h1
    · have := congrFun (congrArg φ h0) i
      simp only [e, AlgEquiv.apply_symm_apply, map_zero, Pi.single_eq_same, Pi.zero_apply] at this
      exact hi1 this
    · have := congrFun (congrArg φ h1) j
      simp only [e, AlgEquiv.apply_symm_apply, map_one, Pi.single_eq_of_ne hij.symm, Pi.one_apply] at this
      exact hj1 this.symm
  exact IsArtinianRing.isField_of_isReduced_of_isLocalRing L

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_localization_of_etale {P E : Type u} [CommRing P] [CommRing E] [Algebra P E] [IsDomain P]
    [IsIntegrallyClosed P] [Algebra.Etale P E] (q : Ideal E) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  classical
  let C := Localization.AtPrime q
  let K := FractionRing P
  have hbij : Function.Bijective (TensorProduct.toIntegralClosure P C K) :=
    TensorProduct.toIntegralClosure_bijective_of_tower (S := E)
      TensorProduct.toIntegralClosure_bijective_of_smooth
      (TensorProduct.toIntegralClosure_bijective_of_isLocalization q.primeCompl)
  have hK : integralClosure P K = ⊥ := (IsIntegrallyClosed.integralClosure_eq_bot_iff K).mpr inferInstance
  have key : ∀ z : C ⊗[P] K, IsIntegral C z → ∃ c : C, algebraMap C (C ⊗[P] K) c = z := by
    intro z hz
    obtain ⟨y, hy⟩ := hbij.2 ⟨z, hz⟩
    have hy' : ((TensorProduct.toIntegralClosure P C K y : integralClosure C (C ⊗[P] K)) : C ⊗[P] K) = z := by
      rw [hy]
    rw [← hy']
    clear hy hy'
    induction y with
    | add a b ha hb =>
      obtain ⟨c1, h1⟩ := ha
      obtain ⟨c2, h2⟩ := hb
      exact ⟨c1 + c2, by simp [map_add, h1, h2]⟩
    | tmul c k =>
      have hk : (k : K) ∈ (⊥ : Subalgebra P K) := hK ▸ k.2
      obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hk
      refine ⟨algebraMap P C a * c, ?_⟩
      simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, Subalgebra.coe_val, ← ha]
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Algebra.algebraMap_eq_smul_one (A := K) a, ← TensorProduct.smul_tmul, Algebra.smul_def]
  have : Module.Flat P C := Module.Flat.trans P E C
  have hinj : Function.Injective (algebraMap C (C ⊗[P] K)) := by
    have : ⇑(algebraMap C (C ⊗[P] K)) =
        (LinearMap.lTensor C (Algebra.linearMap P K)) ∘ (Algebra.TensorProduct.rid P P C).symm := by
      funext x; simp [Algebra.TensorProduct.algebraMap_apply]
    rw [this]
    exact (Module.Flat.lTensor_preserves_injective_linearMap _ (IsFractionRing.injective P K)).comp
      (AlgEquiv.injective _)
  have : Nontrivial (C ⊗[P] K) := hinj.nontrivial
  let e := Algebra.TensorProduct.comm P C K
  have : Nontrivial (K ⊗[P] C) := e.symm.toEquiv.nontrivial
  have : Module.Finite K (K ⊗[P] C) := Algebra.FormallyUnramified.finite_of_free K _
  have : IsArtinianRing (K ⊗[P] C) := IsArtinianRing.of_finite K _
  have : IsReduced (K ⊗[P] C) := Algebra.FormallyUnramified.isReduced_of_field K _
  have hF' : IsField (K ⊗[P] C) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isField_of_isArtinianRing_of_reduced fun x hx => ?_
    have hx' : e.symm x * e.symm x = e.symm x := by rw [← map_mul, hx]
    have hint : IsIntegral C (e.symm x) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub (by simp)
      · simp [pow_two, hx']
    obtain ⟨c, hc⟩ := key _ hint
    have hcc : c * c = c := hinj (by rw [map_mul, hc, hx'])
    rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.eq_zero_or_one_of_idempotent_of_isLocalRing hcc with h0 | h1
    · left
      have : e.symm x = 0 := by rw [← hc, h0, map_zero]
      simpa using congrArg e this
    · right
      have : e.symm x = 1 := by rw [← hc, h1, map_one]
      simpa using congrArg e this
  have hF : IsField (C ⊗[P] K) := e.toRingEquiv.toMulEquiv.isField hF'
  have hT : IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors P)) (C ⊗[P] K) :=
    IsLocalization.tensor (S := C) K (nonZeroDivisors P)
  let := hF.toField
  have hdom : IsDomain C := hinj.isDomain _
  have hloc : IsLocalization (nonZeroDivisors C) (C ⊗[P] K) := by
    refine IsLocalization.of_le (Algebra.algebraMapSubmonoid C (nonZeroDivisors P)) _ ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
      have hu := IsLocalization.map_units (M := Algebra.algebraMapSubmonoid C (nonZeroDivisors P))
        (C ⊗[P] K) ⟨algebraMap P C a, a, ha, rfl⟩
      rw [show ((⟨algebraMap P C a, a, ha, rfl⟩ : Algebra.algebraMapSubmonoid C (nonZeroDivisors P)) : C) = 0
        from h0, map_zero] at hu
      exact not_isUnit_zero hu
    · intro r hr
      exact Ne.isUnit ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hr))
  have : IsFractionRing C (C ⊗[P] K) := hloc
  exact ⟨hdom, (isIntegrallyClosed_iff (C ⊗[P] K)).mpr fun hx => key _ hx⟩

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_mvPolynomial_fin (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) A)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).toRingEquiv.symm
  | n + 1 => by
    have := isIntegrallyClosed_mvPolynomial_fin A n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A n).toRingEquiv.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_localization_of_smooth_of_domain {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra.Smooth A B] (q : Ideal B) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨f, hfq, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := q)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_mvPolynomial_fin A n
  let Bf := Localization.Away f
  let q' : Ideal Bf := q.map (algebraMap B Bf)
  have hdisj : Disjoint (Submonoid.powers f : Set B) q := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hfq (‹q.IsPrime›.mem_of_pow_mem k hk)
  have hq' : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) Bf q ‹_› hdisj
  have hcomap : q'.under B = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) Bf ‹q.IsPrime› hdisj
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_localization_of_etale (P := MvPolynomial (Fin n) A) (E := Bf) q'
  have hl : IsLocalization q.primeCompl (Localization.AtPrime q') := by
    have h0 : IsLocalization.AtPrime (Localization.AtPrime q') (q'.under B) := inferInstance
    simpa only [hcomap] using h0
  let e : Localization.AtPrime q ≃+* Localization.AtPrime q' :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Localization.AtPrime q')).toRingEquiv
  exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_localization_of_smooth {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Smooth A B]
    (hA : ∀ (p : Ideal A) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal B) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let p := q.comap (algebraMap A B)
  obtain ⟨h1, h2⟩ := hA p
  let Rp := Localization.AtPrime p
  let M := Algebra.algebraMapSubmonoid B p.primeCompl
  let Sp := Localization M
  have : Algebra.IsPushout A Rp B Sp := .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
  have : Algebra.Smooth Rp Sp := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv A Rp B Sp)
  have hdisj : Disjoint (M : Set B) q := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hq
    exact ha hq
  let q' : Ideal Sp := q.map (algebraMap B Sp)
  have hq' : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M Sp q ‹_› hdisj
  have hcomap : q'.under B = q :=
    IsLocalization.under_map_of_isPrime_disjoint M Sp ‹q.IsPrime› hdisj
  obtain ⟨h3, h4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_localization_of_smooth_of_domain (A := Rp) (B := Sp) q'
  have hl : IsLocalization q.primeCompl (Localization.AtPrime q') := by
    have h0 : IsLocalization.AtPrime (Localization.AtPrime q') (q'.under B) := inferInstance
    simpa only [hcomap] using h0
  let e : Localization.AtPrime q ≃+* Localization.AtPrime q' :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Localization.AtPrime q')).toRingEquiv
  exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.LocalizationsOfSmoothAlgebras
