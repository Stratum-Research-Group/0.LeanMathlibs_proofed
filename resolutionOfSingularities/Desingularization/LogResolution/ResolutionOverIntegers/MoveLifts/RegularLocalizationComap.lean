import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.RegularLocalRingOfPolynomialLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
universe u_1 u_2

theorem Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization.isRegularLocalRing_localization_comap_ringEquiv {R : Type u_1} {R' : Type u_2} [CommRing R] [CommRing R'] (e : R ≃+* R')
    (Q : Ideal R') [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) →
      IsRegularLocalRing (Localization.AtPrime (Ideal.comap e Q)) := by
  intro h
  have hQ : Ideal.comap e.symm (Ideal.comap e Q) = Q := by
    ext x
    simp only [Ideal.mem_comap, RingEquiv.apply_symm_apply]
  exact Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_ringEquiv_comap e.symm (Ideal.comap e Q) (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hQ.symm h)

theorem Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization.isRegularLocalRing_localization_comap_polynomial {R : Type u_1} [CommRing R] [IsNoetherianRing R] (p : Ideal (Polynomial R))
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
  exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization.isRegularLocalRing_of_localization_polynomial _ p' hmax hr

theorem Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization.isRegularLocalRing_localization_comap_mvPolynomial (A : Type u_1) [CommRing A] [IsNoetherianRing A] (ι : Type u_2) [Finite ι]
    (Q : Ideal (MvPolynomial ι A)) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) →
      IsRegularLocalRing (Localization.AtPrime (Ideal.comap (algebraMap A (MvPolynomial ι A)) Q)) := by
  have fin : ∀ (n : ℕ) (Q : Ideal (MvPolynomial (Fin n) A)) [Q.IsPrime],
      IsRegularLocalRing (Localization.AtPrime Q) →
        IsRegularLocalRing (Localization.AtPrime (Ideal.comap (algebraMap A (MvPolynomial (Fin n) A)) Q)) := by
    intro n
    induction n with
    | zero =>
      intro Q _ h
      let e : A ≃+* MvPolynomial (Fin 0) A := (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
      have he : Ideal.comap e Q = Ideal.comap (algebraMap A (MvPolynomial (Fin 0) A)) Q := by
        ext x
        simp only [Ideal.mem_comap]
        have hx : e x = algebraMap A (MvPolynomial (Fin 0) A) x :=
          (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.commutes x
        rw [hx]
      exact Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq he (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization.isRegularLocalRing_localization_comap_ringEquiv e Q h)
    | succ n ih =>
      intro Q _ h
      let e : Polynomial (MvPolynomial (Fin n) A) ≃+* MvPolynomial (Fin (n + 1)) A :=
        (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv
      have h1 := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization.isRegularLocalRing_localization_comap_ringEquiv e Q h
      have h2 := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization.isRegularLocalRing_localization_comap_polynomial (Ideal.comap e Q) h1
      have h3 := ih _ h2
      refine Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq ?_ h3
      ext x
      simp only [Ideal.mem_comap]
      have hx : e (Polynomial.C (algebraMap A (MvPolynomial (Fin n) A) x)) =
          algebraMap A (MvPolynomial (Fin (n + 1)) A) x := by
        rw [← Polynomial.algebraMap_apply]
        exact (MvPolynomial.finSuccEquiv A n).symm.commutes x
      rw [hx]
  intro h
  let e : MvPolynomial (Fin (Nat.card ι)) A ≃+* MvPolynomial ι A :=
    (MvPolynomial.renameEquiv A (Finite.equivFin ι).symm).toRingEquiv
  have h1 := fin _ _ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization.isRegularLocalRing_localization_comap_ringEquiv e Q h)
  refine Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq ?_ h1
  ext x
  simp only [Ideal.mem_comap]
  have hx : e (algebraMap A (MvPolynomial (Fin (Nat.card ι)) A) x) = algebraMap A (MvPolynomial ι A) x :=
    (MvPolynomial.renameEquiv A (Finite.equivFin ι).symm).commutes x
  rw [hx]
