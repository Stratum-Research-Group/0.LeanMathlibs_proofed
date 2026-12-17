import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalizationModelPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IsoOfAffineSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k)

theorem exists_normalizationModel_point_eq_of_mem_normalization (R' : Subalgebra k K) (hR' : R' ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.normalization M.pointSpace) : ∃ x', (normalizationModel M hNF).point x' = R' := by
  have := isFinite_fromNormalization M hNF
  obtain ⟨_, ⟨x, rfl⟩, hsp, hdom⟩ := hR'
  obtain ⟨hloc, hle, hfrac⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 hsp
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hne := genericPoint_mem_of_mem hxU
  have hW : IsAffineOpen (fromNormalization S ⁻¹ᵁ U) := hU.preimage (fromNormalization S)
  have : IsLocalRing R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing.1 hloc
  have hBR : ∀ b : Γ(normalization S, fromNormalization S ⁻¹ᵁ U), sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b ∈ R' := fun b =>
    hle (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.2 (isIntegral_point_of_isIntegral_sections M hxU _ (isIntegral_sectionsToField_normalizationModel M hNF hne hU b)))
  let ψ : Γ(normalization S, fromNormalization S ⁻¹ᵁ U) →+* R' := (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne)).codRestrict R'.toSubring hBR
  let p : PrimeSpectrum Γ(normalization S, fromNormalization S ⁻¹ᵁ U) := ⟨Ideal.comap ψ (IsLocalRing.maximalIdeal R'), inferInstance⟩
  have hx' : hW.fromSpec p ∈ fromNormalization S ⁻¹ᵁ U := by
    have : hW.fromSpec p ∈ Set.range hW.fromSpec := ⟨p, rfl⟩
    rwa [hW.range_fromSpec] at this
  letI : Algebra Γ(normalization S, fromNormalization S ⁻¹ᵁ U) ((normalization S).presheaf.stalk (hW.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk (normalization S).presheaf ⟨_, hx'⟩
  have hloc' := hW.isLocalization_stalk' p hx'
  have hunit : ∀ t : Γ(normalization S, fromNormalization S ⁻¹ᵁ U),
      IsUnit (((normalization S).presheaf.germ _ _ hx').hom t) ↔ IsUnitIn R' (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t) := by
    intro t
    rw [show IsUnit (((normalization S).presheaf.germ _ _ hx').hom t) ↔ _ from
      @IsLocalization.AtPrime.isUnit_to_map_iff _ _ _ _ _ p.asIdeal _ hloc' t]
    rw [show IsUnitIn R' (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t) ↔ IsUnit (ψ t) from Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff_isUnit (ψ t)]
    show ¬ (ψ t ∈ IsLocalRing.maximalIdeal R') ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine ⟨hW.fromSpec p, le_antisymm (fun y hy => ?_) (fun y hy => ?_)⟩
  · obtain ⟨c, rfl⟩ := (mem_point_iff _).1 hy
    obtain ⟨b, t, ht, hct⟩ := exists_germ_mul_eq_germ hW hx' c
    have hu := (hunit t).1 ht
    have h2 := congrArg (stalkToField (normalizationModel M hNF) _) hct
    rw [map_mul, stalkToField_germ, stalkToField_germ] at h2
    rw [eq_div_of_mul_eq hu.2.1 h2, div_eq_mul_inv]
    exact mul_mem (hBR b) hu.2.2
  · obtain ⟨c, hc, d, hd, hud, rfl⟩ := hfrac y hy
    obtain ⟨m1, hm1, b1, hb1⟩ := exists_unit_mul_eq_sectionsToField_normalizationModel M hNF hU hxU c (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.1 hc)
    obtain ⟨m2, hm2, b2, hb2⟩ := exists_unit_mul_eq_sectionsToField_normalizationModel M hNF hU hxU d (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.1 hd)
    have hu1 : IsUnitIn (M.point x) (sectionsToField M hne m1) := by rw [← stalkToField_germ M hxU]; exact (isUnitIn_stalkToField_iff _ _).2 hm1
    have hu2 : IsUnitIn (M.point x) (sectionsToField M hne m2) := by rw [← stalkToField_germ M hxU]; exact (isUnitIn_stalkToField_iff _ _).2 hm2
    set t := b2 * ((fromNormalization S).app U).hom m1
    set n := b1 * ((fromNormalization S).app U).hom m2
    have ht : sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t = sectionsToField M hne m2 * d * sectionsToField M hne m1 := by
      rw [map_mul, sectionsToField_normalizationModel_app, ← hb2]
    have hn : sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) n = sectionsToField M hne m1 * c * sectionsToField M hne m2 := by
      rw [map_mul, sectionsToField_normalizationModel_app, ← hb1]
    have htu : IsUnitIn R' (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t) := by
      rw [ht]
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono hdom.1 hu2) hud)
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono hdom.1 hu1)
    have htu' : IsUnitIn ((normalizationModel M hNF).point (hW.fromSpec p)) (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t) := by
      rw [← stalkToField_germ (normalizationModel M hNF) hx']
      exact (isUnitIn_stalkToField_iff _ _).2 ((hunit t).2 htu)
    have hcd : c / d = sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) n * (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t)⁻¹ := by
      rw [hn, ht, ← div_eq_mul_inv]
      have h1 := hu1.2.1
      have h2 := hu2.2.1
      have h3 := hud.2.1
      field_simp
    rw [hcd]
    exact mul_mem (sectionsToField_normalizationModel_mem_point M hNF hx' n) htu'.2.2

theorem isIntegrallyClosed_normalizationModel_point (x' : normalization S) : IsIntegrallyClosed ((normalizationModel M hNF).point x') := by
  obtain ⟨P, hP, he⟩ := normalizationModel_point_mem_spec_normalization M hNF x'
  have hN : ∀ z : K, IsIntegral ((normalizationModel M hNF).point x') z → z ∈ (normalizationModel M hNF).point x' := by
    rw [he]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_localizationAt_of_isIntegral hP (mem_normalization_of_isIntegral _)
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isIntegrallyClosed_of_isNormal (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isFractionRing_of_isFractionField (isFractionField_point _ x')) hN

theorem normalizationModel_point_eq_of_isIntegrallyClosed (x' : normalization S) (h : IsIntegrallyClosed (M.point (fromNormalization S x'))) : (normalizationModel M hNF).point x' = M.point (fromNormalization S x') := by
  have hn : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (M.point (fromNormalization S x')) = M.point (fromNormalization S x') := le_antisymm
    (fun z hz => mem_of_isIntegral_of_isIntegrallyClosed (isFractionField_point M _) h z (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.1 hz))
    (fun z hz => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : M.point (fromNormalization S x')))))
  have := normalizationModel_point_mem_spec_normalization M hNF x'
  rw [hn] at this
  exact eq_of_mem_spec_of_dominates (isLocalSubalgebra_point M _) this (normalizationModel_point_dominates M hNF x')

theorem isIntegrallyClosed_sections_of_isIntegrallyClosed_point {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)
    (hV : ∀ x ∈ U, IsIntegrallyClosed (M.point x)) : IsIntegrallyClosed Γ(S, U) := by
  have : Nonempty U := ⟨⟨_, hne⟩⟩
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hpm => ?_
  let y : PrimeSpectrum Γ(S, U) := ⟨p, hpm.isPrime⟩
  have hy : hU.fromSpec y ∈ U := by
    have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at this
  letI : Algebra Γ(S, U) (S.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨_, hy⟩
  have hloc' := hU.isLocalization_stalk' y hy
  have : IsIntegrallyClosed (S.presheaf.stalk (hU.fromSpec y)) := (isIntegrallyClosed_stalk_iff_point M _).2 (hV _ hy)
  have hloc2 : IsLocalization p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) := hloc'
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

theorem isIso_fromNormalization_restrict (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) (V : S.Opens) (hV : ∀ x ∈ V, IsIntegrallyClosed (M.point x)) : IsIso (fromNormalization S ∣_ V) := by
  have := isFinite_fromNormalization M hNF
  refine isIso_restrict_of_bijective_app (fromNormalization S) V fun U hU hUV => ?_
  by_cases hne : genericPoint S ∈ U
  · exact fromNormalization_app_bijective M hU hne (isIntegrallyClosed_sections_of_isIntegrallyClosed_point M hU hne fun x hx => hV x (hUV hx))
  · have hU0 : U = ⊥ := eq_bot_iff.2 fun x hx => (hne (genericPoint_mem_of_mem hx)).elim
    subst hU0
    have : Subsingleton Γ(normalization S, fromNormalization S ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(normalization S, ⊥))
    exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
universe v

theorem hasNormalizationModels_of_normalizationIsFiniteChart (k : Type v) [CommRing k] (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) : HasNormalizationModels k := by
  intro K _ _ S _ M
  have := M.sep
  have : QuasiSeparatedSpace S := quasiSeparatedSpace_of_quasiSeparated M.s
  have := isFinite_fromNormalization M hNF
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel.normalization S, inferInstance, normalizationModel M hNF, fromNormalization S, inferInstance, fun x' a => normalizationFunctionFieldHom_comp_stalkMap M x' a, ?_, normalizationModel_point_dominates M hNF,
    isIntegrallyClosed_normalizationModel_point M hNF, normalizationModel_point_eq_of_isIntegrallyClosed M hNF, isIso_fromNormalization_restrict M hNF⟩
  ext R'
  constructor
  · rintro ⟨x', rfl⟩
    exact ⟨_, ⟨fromNormalization S x', rfl⟩, normalizationModel_point_mem_spec_normalization M hNF x', normalizationModel_point_dominates M hNF x'⟩
  · intro h
    obtain ⟨x', hx'⟩ := exists_normalizationModel_point_eq_of_mem_normalization M hNF R' h
    exact ⟨x', hx'⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
