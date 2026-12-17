import Mathlib

namespace Foliation.AllRanks.Global.FieldCriterion

open Module TensorProduct

theorem finrank_quotient_tensor_eq_finrank {R : Type*} [CommRing R] [IsDomain R] (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Flat R M] [Module.Finite R M] (P : Ideal R) [hP : P.IsMaximal] :
    finrank (R ⧸ P) ((R ⧸ P) ⊗[R] M) = finrank R M := by
  letI := Ideal.Quotient.field P
  rw [← Ideal.finrank_fiber_eq_finrank (M := M) P]
  have e := AlgebraTensorModule.cancelBaseChange R (R ⧸ P) P.ResidueField P.ResidueField M
  rw [← e.finrank_eq]
  exact (Module.finrank_baseChange).symm

theorem exists_notMem_forall_mem_of_isClosed {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (Z : Set (PrimeSpectrum B)) (hZ : IsClosed Z) (p : PrimeSpectrum A)
    (hp : ∀ z ∈ Z, PrimeSpectrum.comap (algebraMap A B) z ≠ p) :
    ∃ f : A, f ∉ p.asIdeal ∧ ∀ z ∈ Z, algebraMap A B f ∈ z.asIdeal := by
  have hcl : IsClosed (PrimeSpectrum.comap (algebraMap A B) '' Z) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap A B)
      (algebraMap_isIntegral_iff.mpr inferInstance) Z hZ
  have hpo : p ∈ (PrimeSpectrum.comap (algebraMap A B) '' Z)ᶜ := by
    rintro ⟨z, hz, hzp⟩; exact hp z hz hzp
  obtain ⟨U, ⟨f, rfl⟩, hpU, hUs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpo
    hcl.isOpen_compl
  refine ⟨f, hpU, fun z hz => ?_⟩
  by_contra hfz
  have : PrimeSpectrum.comap (algebraMap A B) z ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := hfz
  exact hUs this ⟨z, hz, rfl⟩

theorem exists_le_isPrime_comap_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] (hP : P.comap (algebraMap A B) ≤ p) :
    ∃ P' : Ideal B, P ≤ P' ∧ P'.IsPrime ∧ P'.comap (algebraMap A B) = p :=
  Ideal.exists_ideal_over_prime_of_isIntegral p P hP

theorem exists_free_away_of_primesOver {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] (M : Type*) [AddCommGroup M] [Module B M] [Module.FinitePresentation B M]
    (p : Ideal A) [p.IsPrime] (hinj : ∀ a : A, a ∉ p → algebraMap A B a ≠ 0)
    (H : ∀ P : PrimeSpectrum B, P.asIdeal.comap (algebraMap A B) = p → P ∈ freeLocus B M) :
    ∃ f : A, f ∉ p ∧ Module.Free (Localization.Away (algebraMap A B f))
        (LocalizedModule.Away (algebraMap A B f) M) ∧
      finrank (Localization.Away (algebraMap A B f)) (LocalizedModule.Away (algebraMap A B f) M) =
        finrank B M := by
  classical
  set n := finrank B M with hn
  set S : Submonoid B := Algebra.algebraMapSubmonoid B p.primeCompl with hS
  let BS := Localization S
  let MS := LocalizedModule S M
  have hdisj : ∀ P' : Ideal B, P'.comap (algebraMap A B) = p → Disjoint (S : Set B) P' := by
    intro P' hP'
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hmem
    exact ha (hP' ▸ (Ideal.mem_comap.2 hmem))
  have goUp : ∀ Q : Ideal BS, Q.IsPrime → ∃ Q' : Ideal BS, Q ≤ Q' ∧ Q'.IsPrime ∧
      (Q'.comap (algebraMap B BS)).comap (algebraMap A B) = p := by
    intro Q hQ
    have hle : (Q.comap (algebraMap B BS)).comap (algebraMap A B) ≤ p := by
      intro a ha
      by_contra hap
      have hu : IsUnit (algebraMap B BS (algebraMap A B a)) :=
        IsLocalization.map_units BS (⟨algebraMap A B a, ⟨a, hap, rfl⟩⟩ : S)
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 (Ideal.mem_comap.1 ha)) hu)
    haveI : (Q.comap (algebraMap B BS)).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨P', hPP', hP', hP'p⟩ := exists_le_isPrime_comap_eq p _ hle
    have hd := hdisj P' hP'p
    refine ⟨P'.map (algebraMap B BS), ?_, IsLocalization.isPrime_of_isPrime_disjoint S BS P' hP' hd, ?_⟩
    · calc Q = (Q.comap (algebraMap B BS)).map (algebraMap B BS) := (IsLocalization.map_under S BS Q).symm
        _ ≤ P'.map (algebraMap B BS) := Ideal.map_mono hPP'
    · rw [show Ideal.comap (algebraMap B BS) (Ideal.map (algebraMap B BS) P') = P' from
        IsLocalization.under_map_of_isPrime_disjoint S BS hP' hd, hP'p]
  have hfree : ∀ Q : PrimeSpectrum BS, Q ∈ freeLocus BS MS := by
    intro Q
    rw [freeLocus_localization, Set.mem_preimage]
    obtain ⟨Q', hQQ', hQ', hQ'p⟩ := goUp Q.asIdeal Q.isPrime
    have h1 := H (PrimeSpectrum.comap (algebraMap B BS) ⟨Q', hQ'⟩) hQ'p
    have hsp : PrimeSpectrum.comap (algebraMap B BS) Q ⤳ PrimeSpectrum.comap (algebraMap B BS) ⟨Q', hQ'⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).1 (Ideal.comap_mono hQQ')
    exact hsp.mem_open isOpen_freeLocus h1
  haveI hproj : Module.Projective BS MS := (freeLocus_eq_univ_iff).1 (Set.eq_univ_of_forall hfree)
  have hmax : ∀ Q : Ideal BS, Q.IsMaximal → (Q.comap (algebraMap B BS)).comap (algebraMap A B) = p := by
    intro Q hQ
    obtain ⟨Q', hQQ', hQ', hQ'p⟩ := goUp Q hQ.isPrime
    rwa [hQ.eq_of_le hQ'.ne_top hQQ']
  haveI : _root_.Finite (MaximalSpectrum BS) := by
    have hfin : (p.primesOver B).Finite := Algebra.QuasiFinite.finite_primesOver p
    have := hfin.to_subtype
    refine _root_.Finite.of_injective (β := p.primesOver B)
      (fun Q => ⟨Q.asIdeal.comap (algebraMap B BS), Ideal.comap_isPrime _ _,
        ⟨(hmax Q.asIdeal Q.isMaximal).symm⟩⟩) ?_
    intro Q₁ Q₂ h
    have h' : Q₁.asIdeal.comap (algebraMap B BS) = Q₂.asIdeal.comap (algebraMap B BS) :=
      congrArg Subtype.val h
    apply MaximalSpectrum.ext
    rw [← IsLocalization.map_under S BS Q₁.asIdeal, ← IsLocalization.map_under S BS Q₂.asIdeal]
    exact congrArg (Ideal.map (algebraMap B BS)) h'
  have hSle : S ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (hinj a ha)
  haveI : IsDomain BS := IsLocalization.isDomain_localization hSle
  haveI : Module.Flat BS MS := Module.Flat.of_projective
  have hrkS : finrank BS MS = n := by
    rw [IsLocalization.finrank_eq BS S hSle, IsLocalizedModule.finrank_eq S (LocalizedModule.mkLinearMap S M) hSle]
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq BS MS n (fun P => by
    rw [finrank_quotient_tensor_eq_finrank MS P.asIdeal, hrkS])
  let fN : (Fin n →₀ B) →ₗ[B] (Fin n →₀ BS) := Finsupp.mapRange.linearMap (Algebra.linearMap B BS)
  let fM := LocalizedModule.mkLinearMap S M
  let l : MS ≃ₗ[B] (Fin n →₀ BS) := b.repr.restrictScalars B
  obtain ⟨r, hr, l', -⟩ := Module.FinitePresentation.exists_lift_equiv_of_isLocalizedModule S fM fN l
  obtain ⟨a, ha, rfl⟩ := hr
  have ha0 : algebraMap A B a ≠ 0 := hinj a ha
  haveI : IsDomain (Localization.Away (algebraMap A B a)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  refine ⟨a, ha, ?_, ?_⟩
  · haveI : Module.Free (Localization.Away (algebraMap A B a))
        (LocalizedModule.Away (algebraMap A B a) (Fin n →₀ B)) :=
      Module.free_of_isLocalizedModule (Submonoid.powers (algebraMap A B a))
        (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap A B a)) (Fin n →₀ B))
    exact Module.Free.of_equiv l'.symm
  · rw [l'.finrank_eq, Module.finrank_of_isLocalizedModule_of_free (Localization.Away (algebraMap A B a))
      (Submonoid.powers (algebraMap A B a))
      (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap A B a)) (Fin n →₀ B))]
    simp

end Foliation.AllRanks.Global.FieldCriterion
