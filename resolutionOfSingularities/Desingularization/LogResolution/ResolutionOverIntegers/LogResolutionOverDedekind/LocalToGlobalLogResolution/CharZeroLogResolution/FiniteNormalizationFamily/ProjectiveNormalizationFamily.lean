import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.FiniteNormalizationFamily.HomogeneousIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveNormalizationFamily
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Topology

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveNormalizationFamily

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteIntegralClosureOfFiniteType in
theorem finiteIntegralClosureHomogeneousQuotient_of_gradedCompletion (hCD : CompleteDomainFiniteOverNormal.{u}) (hPC : MvPowerSeriesIsAdicComplete.{u})
    (hGD : GradedCompletionIsDomain.{u}) (hDesc : IntegralClosureFiniteOfGradedCompletion.{u}) : FiniteIntegralClosureHomogeneousQuotientResidueCharZero.{u} := by
  intro A _ _ _ hA hF N S _ _ _ φ hφ hhom
  have hI : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  have : IsDomain (GradedCompletion A N (RingHom.ker φ.toRingHom)) := hGD A N _ hI hhom
  let e := residueFieldMvPowerSeriesEquiv A N
  have hF' : CharZero (ResidueField (MvPowerSeries (Fin N) A)) :=
    charZero_of_injective_ringHom (f := (e.symm : ResidueField A →+* _)) e.symm.injective
  obtain ⟨R, _, _, _, _, _, hinj, hfin, hch⟩ := hCD (MvPowerSeries (Fin N) A) (hPC A hA N) hF'
    (GradedCompletion A N (RingHom.ker φ.toRingHom)) Ideal.Quotient.mk_surjective
  have hR : IsJapanese R := isJapanese_of_charZero R
  have hN2 := isJapanese_of_finite hinj hfin hR
  exact hDesc A N S φ hφ hhom (hN2 _ (fun _ _ h => h) (Module.Finite.self _))

theorem finiteIntegralClosureHomogeneousQuotient_of_completeDomainFinite (hCD : CompleteDomainFiniteOverNormal.{u}) : FiniteIntegralClosureHomogeneousQuotientResidueCharZero.{u} :=
  finiteIntegralClosureHomogeneousQuotient_of_gradedCompletion hCD mvPowerSeriesIsAdicComplete HomogeneousExpansion.gradedCompletionIsDomain
    (integralClosureFiniteOfGradedCompletion_of_homogeneousFractions integralClosureSpannedByHomogeneousFractions)

theorem existsFiniteProjectiveNormalizationFamily_of_homogeneousQuotient (hG : FiniteIntegralClosureHomogeneousQuotientResidueCharZero.{u}) (hFB : IsBirationalOfFiniteOfGenericIso.{u}) : ExistsFiniteProjectiveNormalizationFamily.{u} := by
  intro A _ _ _ hA hF Y f hred hP
  haveI := hred
  have hP' := hP
  obtain ⟨N, j, hj, hjf⟩ := hP
  haveI := hj
  haveI : IsNoetherian Y := isNoetherianOfProjective A Y f hP'
  haveI : IsProper f := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.projOverIsProper f hP'
  let ι := ↥(irreducibleComponents Y)
  haveI hιf : Finite ι := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  let Yc := fun c : ι => Y.irreducibleComponent c.1 c.2
  let ιc := fun c : ι => Y.irreducibleComponentι c.1 c.2
  haveI hYi : ∀ c : ι, IsIntegral (Yc c) := fun c => isIntegral_irreducibleComponent Y c.1 c.2
  have hc : ∀ c : ι, ∃ (W : Scheme.{u}) (π : W ⟶ Yc c), IsIntegral W ∧ IsNormalScheme W ∧ IsFinite π ∧
      IsBirational π ∧ IsProjectiveOver (π ≫ (ιc c ≫ j) ≫ projectiveSpaceOfDim.toSpec A N) := fun c =>
    exists_finite_birational_normal_isProjectiveOver hG hFB A hA hF N (ιc c ≫ j) inferInstance
  choose Wc πc hWi hWn hWf hWb hWp using hc
  haveI := hWi
  haveI := hWf
  let ν : ∀ c, Wc c ⟶ Y := fun c => πc c ≫ ιc c
  have hνf : ∀ c, ν c ≫ f = πc c ≫ (ιc c ≫ j) ≫ projectiveSpaceOfDim.toSpec A N := fun c => by
    simp only [ν, Category.assoc, hjf]
  have hproj : ∀ c, IsProjectiveOver (ν c ≫ f) := fun c => by rw [hνf]; exact hWp c
  refine ⟨ι, hιf, Wc, ν, fun c => inferInstance, ⟨fun c => ⟨hWi c, hWn c, inferInstance⟩, ?_⟩, hproj⟩
  choose Uc hUd hUpd hUiso using hWb
  have ht : ∀ c, ∃ t : Set Y, IsOpen t ∧ ιc c ⁻¹' t = (Uc c : Set (Yc c)) := fun c =>
    (ιc c).isEmbedding.isInducing.isOpen_iff.mp (Uc c).isOpen
  choose t ht ht' using ht
  let O : ι → Y.Opens := fun c => ⟨t c ∩ (Y.irreducibleComponentOpen c.1 : Set Y),
    (ht c).inter (Y.irreducibleComponentOpen c.1).isOpen⟩
  let V : Y.Opens := ⨆ c, O c
  have hν : ∀ c (a : Wc c), ν c a = ιc c (πc c a) := fun c a => rfl
  have hrange : ∀ c (y : Yc c), ιc c y ∈ c.1 := fun c y => (range_irreducibleComponentι Y c.1 c.2).subset ⟨y, rfl⟩
  have hcomp : ∀ (c d : ι) (x : Y), x ∈ Y.irreducibleComponentOpen c.1 → x ∈ d.1 → d = c := by
    intro c d x hx hxd
    by_contra hne
    have hx' : x ∈ (⋃₀ (irreducibleComponents Y \ {c.1}))ᶜ := hx
    exact hx' ⟨d.1, ⟨d.2, fun h => hne (Subtype.ext h)⟩, hxd⟩
  have hmemV : ∀ c (a : Wc c), ν c a ∈ V →
      πc c a ∈ Uc c ∧ ιc c (πc c a) ∈ Y.irreducibleComponentOpen c.1 := by
    intro c a ha
    obtain ⟨e, he⟩ := TopologicalSpace.Opens.mem_iSup.mp ha
    have he' : ν c a ∈ t e ∧ ν c a ∈ Y.irreducibleComponentOpen e.1 := he
    have hce : c = e := hcomp e c _ he'.2 (hrange c _)
    subst hce
    refine ⟨?_, he'.2⟩
    have : πc c a ∈ ιc c ⁻¹' t c := he'.1
    rwa [ht'] at this
  have hmemO : ∀ c (y : Yc c), y ∈ Uc c → ιc c y ∈ Y.irreducibleComponentOpen c.1 → ιc c y ∈ V := by
    intro c y hy hy'
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨c, ?_, hy'⟩
    show y ∈ ιc c ⁻¹' t c
    rw [ht']
    exact hy
  have hne : ∀ c, ∃ y : Yc c, y ∈ Uc c ∧ ιc c y ∈ Y.irreducibleComponentOpen c.1 := by
    intro c
    obtain ⟨x0, hx0⟩ := irreducibleComponentOpen_nonempty Y c.1 c.2
    obtain ⟨y0, hy0⟩ : x0 ∈ Set.range (ιc c) :=
      (range_irreducibleComponentι Y c.1 c.2).symm.subset (irreducibleComponentOpen_subset Y c.1 c.2 hx0)
    have hA : ((ιc c ⁻¹ᵁ Y.irreducibleComponentOpen c.1 : (Yc c).Opens) : Set (Yc c)).Nonempty :=
      ⟨y0, by show ιc c y0 ∈ Y.irreducibleComponentOpen c.1; rw [hy0]; exact hx0⟩
    obtain ⟨y, hyA, hyU⟩ := (hUd c).inter_open_nonempty _
      (ιc c ⁻¹ᵁ Y.irreducibleComponentOpen c.1).isOpen hA
    exact ⟨y, hyU, hyA⟩
  let π : (∐ Wc : Scheme.{u}) ⟶ Y := Sigma.desc ν
  have hπι : ∀ c (w : Wc c), π (Sigma.ι Wc c w) = ν c w := by
    intro c w
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  haveI : ∀ c, CompactSpace (Wc c) := fun c => by
    haveI := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.projOverIsProper _ (hproj c)
    exact QuasiCompact.compactSpace_of_compactSpace (ν c ≫ f)
  haveI : CompactSpace (∐ Wc : Scheme.{u}) := compactSpace_sigma Wc
  haveI : IsZariskiLocalAtSource @LocallyOfFiniteType := HasRingHomProperty.instIsZariskiLocalAtSource
  haveI : LocallyOfFiniteType π := IsZariskiLocalAtSource.sigmaDesc (fun c => inferInstance)
  haveI : IsLocallyNoetherian (∐ Wc : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian (π ≫ f)
  haveI : IsProper π := isProper_sigmaDesc Wc _
  refine ⟨V, ?_, ?_, ?_⟩
  · rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    let c : ι := ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    have hxc : x ∈ c.1 := mem_irreducibleComponent
    have hirr : IsIrreducible c.1 := c.2.1
    have hgen := hirr.isGenericPoint_genericPoint_closure
    rw [(isClosed_of_mem_irreducibleComponents c.1 c.2).closure_eq] at hgen
    obtain ⟨y, hyU, hyA⟩ := hne c
    have hηV : hirr.genericPoint ∈ (V : Set Y) :=
      (hgen.specializes (hrange c y)).mem_open V.isOpen (hmemO c y hyU hyA)
    have hx' : x ∈ closure {hirr.genericPoint} := by rw [hgen.def]; exact hxc
    exact closure_mono (Set.singleton_subset_iff.mpr hηV) hx'
  · rw [dense_iff_inter_open]
    rintro Ω hΩ ⟨w, hwΩ⟩
    obtain ⟨c, a, rfl⟩ := exists_sigmaι_apply_eq Wc w
    have hS : (Sigma.ι Wc c ⁻¹' (π.base ⁻¹' (V : Set Y))).Nonempty := by
      obtain ⟨y, hyU, hyA⟩ := hne c
      haveI := hUiso c
      obtain ⟨w', rfl⟩ := exists_apply_eq_of_isIso_morphismRestrict (πc c) (Uc c) y hyU
      refine ⟨w', ?_⟩
      show π (Sigma.ι Wc c w') ∈ V
      rw [hπι, hν]
      exact hmemO c _ hyU hyA
    obtain ⟨q, hqΩ, hqS⟩ := nonempty_preirreducible_inter (hΩ.preimage (Sigma.ι Wc c).continuous)
      ((V.isOpen.preimage π.continuous).preimage (Sigma.ι Wc c).continuous) ⟨a, hwΩ⟩ hS
    exact ⟨Sigma.ι Wc c q, hqΩ, hqS⟩
  · refine isIso_morphismRestrict_of_bijective_of_isIso_stalkMap π V ?_ ?_ ?_
    · intro w w' hw h
      obtain ⟨c, a, rfl⟩ := exists_sigmaι_apply_eq Wc w
      obtain ⟨d, b, rfl⟩ := exists_sigmaι_apply_eq Wc w'
      rw [hπι] at hw
      rw [hπι, hπι] at h
      obtain ⟨ha, hO⟩ := hmemV c a hw
      have hdc : d = c := hcomp c d _ hO (by rw [← hν, h, hν]; exact hrange d _)
      subst hdc
      rw [hν, hν] at h
      have h2 := (ιc d).isEmbedding.injective h
      haveI := hUiso d
      rw [eq_of_apply_eq_of_isIso_morphismRestrict (πc d) (Uc d) a b ha h2]
    · intro x hx
      obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      have hc' : x ∈ t c ∧ x ∈ Y.irreducibleComponentOpen c.1 := hc
      obtain ⟨y, rfl⟩ : x ∈ Set.range (ιc c) :=
        (range_irreducibleComponentι Y c.1 c.2).symm.subset (irreducibleComponentOpen_subset Y c.1 c.2 hc'.2)
      have hy : y ∈ Uc c := by
        have : y ∈ ιc c ⁻¹' t c := hc'.1
        rwa [ht'] at this
      haveI := hUiso c
      obtain ⟨w, rfl⟩ := exists_apply_eq_of_isIso_morphismRestrict (πc c) (Uc c) y hy
      exact ⟨Sigma.ι Wc c w, (hπι c w).trans (hν c w)⟩
    · intro w hw
      obtain ⟨c, a, rfl⟩ := exists_sigmaι_apply_eq Wc w
      rw [hπι] at hw
      obtain ⟨ha, hO⟩ := hmemV c a hw
      haveI := hUiso c
      have h1 : IsIso ((πc c).stalkMap a) := isIso_stalkMap_of_isIso_morphismRestrict (πc c) (Uc c) a ha
      have h2 : IsIso ((ιc c).stalkMap (πc c a)) := isIso_stalkMap_irreducibleComponentι Y c.1 c.2 _ hO
      have h3 : IsIso ((πc c ≫ ιc c).stalkMap a) := by
        rw [Scheme.Hom.stalkMap_comp]; exact IsIso.comp_isIso' h2 h1
      have h4 : IsIso ((Sigma.ι Wc c ≫ π).stalkMap a) := by
        rw [Scheme.Hom.stalkMap_congr_hom _ _ (Sigma.ι_desc _ c) a]
        exact IsIso.comp_isIso' inferInstance h3
      exact IsIso.of_isIso_fac_right (hh := h4) (Scheme.Hom.stalkMap_comp (Sigma.ι Wc c) π a).symm
end ProjectiveNormalizationFamily

theorem existsFiniteProjectiveNormalizationFamily_of_completeDomainFinite (hCD : CompleteDomainFiniteOverNormal.{u}) : ExistsFiniteProjectiveNormalizationFamily.{u} :=
  ProjectiveNormalizationFamily.existsFiniteProjectiveNormalizationFamily_of_homogeneousQuotient (ProjectiveNormalizationFamily.finiteIntegralClosureHomogeneousQuotient_of_completeDomainFinite hCD) isBirationalOfFiniteOfGenericIso

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
