import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocalizationOverMaximal
universe u_1 u_2

theorem Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization.isRegularLocalRing_localization_comap_ringEquiv_iff {R : Type u_1} {S : Type u_2} [CommRing R] [CommRing S] (e : R ≃+* S)
    (Q : Ideal S) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) ↔
      IsRegularLocalRing (Localization.AtPrime (Ideal.comap e Q)) := by
  constructor
  · intro h
    have hQ : Ideal.comap e.symm (Ideal.comap e Q) = Q := by
      ext x
      simp only [Ideal.mem_comap, RingEquiv.apply_symm_apply]
    exact Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_ringEquiv_comap e.symm (Ideal.comap e Q) (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hQ.symm h)
  · exact Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_ringEquiv_comap e Q

theorem Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization.isRegularLocalRing_localization_comap_C {R : Type u_1} [CommRing R] [IsNoetherianRing R] (p : Ideal (Polynomial R))
    [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) →
      IsRegularLocalRing (Localization.AtPrime (Ideal.comap Polynomial.C p)) := by
  intro hreg
  have key : ∃ (p' : Ideal (Polynomial (Localization.AtPrime
        (Ideal.comap (Polynomial.C : R →+* Polynomial R) p)))) (_ : p'.IsPrime),
      Ideal.comap Polynomial.C p' = IsLocalRing.maximalIdeal _ ∧
      Nonempty (Localization.AtPrime p' ≃+* Localization.AtPrime p) := by
    set P : Ideal R := Ideal.comap (Polynomial.C : R →+* Polynomial R) p with hP
    let _ : Algebra (Polynomial R) (Polynomial (Localization.AtPrime P)) :=
      Polynomial.algebra R (Localization.AtPrime P)
    have hloc : IsLocalization (Submonoid.map (Polynomial.C : R →+* Polynomial R) P.primeCompl)
        (Polynomial (Localization.AtPrime P)) :=
      Polynomial.isLocalization P.primeCompl (Localization.AtPrime P)
    have hdis : Disjoint (↑(Submonoid.map (Polynomial.C : R →+* Polynomial R) P.primeCompl) : Set (Polynomial R))
        ↑p := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ h
      exact hs h
    have hpr := IsLocalization.isPrime_of_isPrime_disjoint _ (Polynomial (Localization.AtPrime P)) p
      inferInstance hdis
    have hcm : Ideal.comap (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P)))
        (Ideal.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P))) p) = p :=
      IsLocalization.under_map_of_isPrime_disjoint _ _ inferInstance hdis
    refine ⟨_, hpr, ?_, ?_⟩
    · have hsq : (Polynomial.C : Localization.AtPrime P →+* Polynomial (Localization.AtPrime P)).comp
          (algebraMap R (Localization.AtPrime P)) =
          (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P))).comp Polynomial.C := by
        ext r
        simp [Polynomial.algebraMap_def]
      have hq : Ideal.comap (algebraMap R (Localization.AtPrime P))
          (Ideal.comap (Polynomial.C : Localization.AtPrime P →+* Polynomial (Localization.AtPrime P))
            (Ideal.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P))) p)) = P := by
        rw [Ideal.comap_comap, hsq, ← Ideal.comap_comap, hcm]
      have hqp : (Ideal.comap (Polynomial.C : Localization.AtPrime P →+* Polynomial (Localization.AtPrime P))
            (Ideal.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P))) p)).IsPrime :=
        Ideal.comap_isPrime _ _
      apply le_antisymm (IsLocalRing.le_maximalIdeal hqp.ne_top)
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
      have hle := Ideal.map_comap_le (f := algebraMap R (Localization.AtPrime P))
        (K := Ideal.comap (Polynomial.C : Localization.AtPrime P →+* Polynomial (Localization.AtPrime P))
            (Ideal.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P))) p))
      rwa [hq] at hle
    · have hT := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Submonoid.map (Polynomial.C : R →+* Polynomial R) P.primeCompl)
        (Localization.AtPrime (Ideal.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P))) p))
        (Ideal.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P))) p)
      have gen : ∀ (I : Ideal (Polynomial R)) [I.IsPrime], I = p →
          IsLocalization.AtPrime (Localization.AtPrime
            (Ideal.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P))) p)) I →
          Nonempty (Localization.AtPrime
            (Ideal.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime P))) p) ≃+*
            Localization.AtPrime p) := by
        intro I _ h hI
        subst h
        exact ⟨(IsLocalization.algEquiv I.primeCompl _ (Localization.AtPrime I)).toRingEquiv⟩
      exact gen _ hcm hT
  obtain ⟨p', hp', hmax, ⟨e⟩⟩ := key
  have hr : IsRegularLocalRing (Localization.AtPrime p') := IsRegularLocalRing.of_ringEquiv e.symm
  exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization.isRegularLocalRing_of_localization_over_maximalIdeal p' hmax

theorem Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization.isRegularLocalRing_localization_laurentPolynomial_iff {A : Type u_1} [CommRing A] [IsNoetherianRing A]
    (Q : Ideal (LaurentPolynomial A)) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) ↔
      IsRegularLocalRing (Localization.AtPrime (Ideal.comap (algebraMap A (LaurentPolynomial A)) Q)) := by
  have hL : IsLocalization (Submonoid.powers (Polynomial.X : Polynomial A)) (LaurentPolynomial A) :=
    LaurentPolynomial.isLocalization
  have hT := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers (Polynomial.X : Polynomial A)) (Localization.AtPrime Q) Q
  have hqp : (Ideal.comap (algebraMap (Polynomial A) (LaurentPolynomial A)) Q).IsPrime := Ideal.comap_isPrime _ _
  let e : Localization.AtPrime (Ideal.comap (algebraMap (Polynomial A) (LaurentPolynomial A)) Q) ≃+*
      Localization.AtPrime Q :=
    (IsLocalization.algEquiv (Ideal.comap (algebraMap (Polynomial A) (LaurentPolynomial A)) Q).primeCompl
      (Localization.AtPrime (Ideal.comap (algebraMap (Polynomial A) (LaurentPolynomial A)) Q))
      (Localization.AtPrime Q)).toRingEquiv
  have hc : Ideal.comap Polynomial.C (Ideal.comap (algebraMap (Polynomial A) (LaurentPolynomial A)) Q) =
      Ideal.comap (algebraMap A (LaurentPolynomial A)) Q := by
    ext a
    simp only [Ideal.mem_comap]
    have ha : algebraMap (Polynomial A) (LaurentPolynomial A) (Polynomial.C a) =
        algebraMap A (LaurentPolynomial A) a := by
      rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
    rw [ha]
  constructor
  · intro h
    have h1 : IsRegularLocalRing
        (Localization.AtPrime (Ideal.comap (algebraMap (Polynomial A) (LaurentPolynomial A)) Q)) :=
      IsRegularLocalRing.of_ringEquiv e.symm
    exact Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hc (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization.isRegularLocalRing_localization_comap_C _ h1)
  · intro h
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_polynomial_of_comap (Ideal.comap (algebraMap (Polynomial A) (LaurentPolynomial A)) Q)
      (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hc.symm h)
    exact IsRegularLocalRing.of_ringEquiv e
