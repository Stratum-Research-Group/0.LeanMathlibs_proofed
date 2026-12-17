import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.VonNeumannRegularRings
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.EtaleAndSmoothLocalizations
section

open TensorProduct

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isIntegral_of_idempotent {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (e : L)
    (he : e * e = e) : IsIntegral R e := by
  refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1),
    Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
  simp [mul_sub, he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isIntegrallyClosed_mvPolynomial_fin (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm
  | n + 1 => by
    have := isIntegrallyClosed_mvPolynomial_fin R n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isDomain_localization_of_etale (P T : Type*) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing T] [Algebra P T] [Algebra.Etale P T] (Q : Ideal T) [Q.IsPrime]
    (Y : Type*) [CommRing Y] [Algebra T Y] [IsLocalization.AtPrime Y Q] : IsDomain Y := by
  let K := FractionRing P
  let ι : T →+* T ⊗[P] K :=
    (Algebra.TensorProduct.includeLeft (R := P) (S := P) (A := T) (B := K)).toRingHom
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeLeft_injective (IsFractionRing.injective P K)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isDomain_localization_of_isVonNeumannRegular ι hι ?_ ?_ Q Y
  · have : Algebra.Etale K (K ⊗[P] T) := inferInstance
    have : Algebra.EssFiniteType K (K ⊗[P] T) := inferInstance
    have := Algebra.FormallyUnramified.finite_of_free K (K ⊗[P] T)
    have : IsArtinianRing (K ⊗[P] T) := isArtinian_of_tower K inferInstance
    have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[P] T)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isVonNeumannRegular_of_ringEquiv (Algebra.TensorProduct.comm P T K).toRingEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isVonNeumannRegular_of_isArtinianRing_of_isReduced _)
  · intro e he
    obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := P) (S := T)
      (B := K)).2 ⟨e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isIntegral_of_idempotent e he⟩
    have hy' := congrArg Subtype.val hy
    suffices H : ∀ y : T ⊗[P] integralClosure P K,
        ∃ t, ι t = ((TensorProduct.toIntegralClosure P T K y : _) : T ⊗[P] K) by
      obtain ⟨t, ht⟩ := H y
      exact ⟨t, ht.trans hy'⟩
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul t c =>
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp c.2
      refine ⟨algebraMap P T a * t, ?_⟩
      have h1 : ((TensorProduct.toIntegralClosure P T K (t ⊗ₜ c) : _) : T ⊗[P] K) =
          t ⊗ₜ (c : K) := rfl
      rw [h1, ← ha]
      show (algebraMap P T a * t) ⊗ₜ[P] (1 : K) = _
      rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    | add y z hy hz =>
      obtain ⟨t1, h1⟩ := hy
      obtain ⟨t2, h2⟩ := hz
      exact ⟨t1 + t2, by simp [map_add, h1, h2]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isDomain_localization_of_smooth (R S : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Algebra.Smooth R S] (Q : Ideal S) [Q.IsPrime]
    (Y : Type*) [CommRing Y] [Algebra S Y] [IsLocalization.AtPrime Y Q] : IsDomain Y := by
  have : Algebra.IsSmoothAt R Q := inferInstance
  obtain ⟨f, hfQ, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := Q)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isIntegrallyClosed_mvPolynomial_fin R n
  have hdisj : Disjoint (Submonoid.powers f : Set S) (Q : Set S) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hfQ
  have hQ' : (Q.map (algebraMap S (Localization.Away f))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ _ ‹_› hdisj
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isDomain_localization_of_etale (MvPolynomial (Fin n) R) (Localization.Away f)
    (Q.map (algebraMap S (Localization.Away f)))
    (Localization.AtPrime (Q.map (algebraMap S (Localization.Away f))))
  have hc : (Q.map (algebraMap S (Localization.Away f))).comap (algebraMap S _) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (M := .powers f) (S := Localization.Away f)
      (I := Q) ‹_› hdisj
  have : IsLocalization.AtPrime (Localization.AtPrime (Q.map (algebraMap S (Localization.Away f))))
      Q := by
    have := IsLocalization.isLocalization_atPrime_localization_atPrime (M := .powers f)
      (Q.map (algebraMap S (Localization.Away f)))
    convert this
    exact hc.symm
  let e := IsLocalization.algEquiv Q.primeCompl Y
    (Localization.AtPrime (Q.map (algebraMap S (Localization.Away f))))
  exact Function.Injective.isDomain e.toRingEquiv.toRingHom e.toRingEquiv.injective

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.EtaleAndSmoothLocalizations
