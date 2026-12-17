import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GroupSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
universe u

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem isRegularLocalRing_atPrime_of_isLocalization_map {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (T : Submonoid R)
    [IsLocalization T S] (w : Ideal R) [w.IsPrime] (hw : Disjoint (T : Set R) w)
    (h : haveI := IsLocalization.isPrime_of_isPrime_disjoint T S w ‹_› hw
      IsRegularLocalRing (Localization.AtPrime (w.map (algebraMap R S)))) :
    IsRegularLocalRing (Localization.AtPrime w) := by
  have := IsLocalization.isPrime_of_isPrime_disjoint T S w ‹_› hw
  have h1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization T
    (Localization.AtPrime (w.map (algebraMap R S))) (w.map (algebraMap R S))
  have h2 := IsLocalization.under_map_of_isPrime_disjoint T S (I := w) ‹_› hw
  rw [Ideal.under_def] at h2
  have e : (Ideal.comap (algebraMap R S) (Ideal.map (algebraMap R S) w)).primeCompl =
      w.primeCompl :=
    Submonoid.ext fun x => by simp only [Ideal.mem_primeCompl_iff, h2]
  have h3 : IsLocalization w.primeCompl (Localization.AtPrime (w.map (algebraMap R S))) :=
    e ▸ h1
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv w.primeCompl
    (Localization.AtPrime (w.map (algebraMap R S))) (Localization.AtPrime w)).toRingEquiv

theorem isRegularLocalRing_atPrime_of_isLocalization {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (T : Submonoid R)
    [IsLocalization T S] [IsRegularRing R] (q : Ideal S) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have h1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization T
    (Localization.AtPrime q) q
  have h2 : IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap R S))) :=
    inferInstance
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (q.comap (algebraMap R S)).primeCompl
      (Localization.AtPrime (q.comap (algebraMap R S))) (Localization.AtPrime q)).toRingEquiv

theorem monomialFreeLocalizationRegular : MonomialFreeLocalizationRegular.{u} := by
  intro κ _ r M c _ w _ hw
  let _ : Algebra (AddMonoidAlgebra κ M) (AddMonoidAlgebra κ (groupSpan M)) :=
    (AddMonoidAlgebra.mapDomainRingHom κ (toGroupSpan M)).toAlgebra
  have : IsLocalization (monomials κ M) (AddMonoidAlgebra κ (groupSpan M)) :=
    isLocalization_mapDomain_of_injective κ (toGroupSpan M) (toGroupSpan_injective M) (exists_eq_toGroupSpan_sub M)
  let _ : Algebra (AddMonoidAlgebra κ (Fin (groupRank M) →₀ ℕ)) (AddMonoidAlgebra κ (groupSpan M)) :=
    (AddMonoidAlgebra.mapDomainRingHom κ (basisCombination M)).toAlgebra
  have : IsLocalization (monomials κ (Fin (groupRank M) →₀ ℕ)) (AddMonoidAlgebra κ (groupSpan M)) :=
    isLocalization_mapDomain_of_injective κ (basisCombination M) (basisCombination_injective M) (exists_eq_basisCombination_sub M)
  have : IsRegularRing (AddMonoidAlgebra κ (Fin (groupRank M) →₀ ℕ)) :=
    (inferInstance : IsRegularRing (MvPolynomial (Fin (groupRank M)) κ))
  have hdis : Disjoint (((monomials κ M).map (MvPolynomial.C (σ := Fin c))) :
      Set (MvPolynomial (Fin c) (AddMonoidAlgebra κ M))) w := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ ha
    exact hw (Multiplicative.toAdd a) ha
  have := IsLocalization.isPrime_of_isPrime_disjoint
    ((monomials κ M).map (MvPolynomial.C (σ := Fin c)))
    (MvPolynomial (Fin c) (AddMonoidAlgebra κ (groupSpan M))) w ‹_› hdis
  apply isRegularLocalRing_atPrime_of_isLocalization_map ((monomials κ M).map (MvPolynomial.C (σ := Fin c)))
    (S := MvPolynomial (Fin c) (AddMonoidAlgebra κ (groupSpan M))) w hdis
  exact isRegularLocalRing_atPrime_of_isLocalization ((monomials κ (Fin (groupRank M) →₀ ℕ)).map (MvPolynomial.C (σ := Fin c)))
    (R := MvPolynomial (Fin c) (AddMonoidAlgebra κ (Fin (groupRank M) →₀ ℕ))) _

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
