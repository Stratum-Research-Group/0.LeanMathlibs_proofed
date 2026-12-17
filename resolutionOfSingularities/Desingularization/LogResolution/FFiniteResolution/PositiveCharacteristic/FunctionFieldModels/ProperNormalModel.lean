import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.NormalizationModelStalks
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.IsoOfAffineSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k)

theorem exists_normalizationModel_stalkSubalgebra_eq (R' : Subalgebra k K) (hR' : R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.normalization M.space) : ∃ x', (normalizationModel M hNF).stalkSubalgebra x' = R' := by
  have := isFinite_normalizationMap M hNF
  obtain ⟨_, ⟨x, rfl⟩, hsp, hdom⟩ := hR'
  obtain ⟨hloc, hle, hfrac⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hsp
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hne := genericPoint_mem_of_mem hxU
  have hW : IsAffineOpen (normalizationMap S ⁻¹ᵁ U) := hU.preimage (normalizationMap S)
  have : IsLocalRing R' := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 hloc
  have hBR : ∀ b : Γ(normalization S, normalizationMap S ⁻¹ᵁ U), sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b ∈ R' := fun b =>
    hle (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 (isIntegral_stalkSubalgebra_of_isIntegral_sections M hxU _ (isIntegral_sectionsToField_normalizationModel M hNF hne hU b)))
  let ψ : Γ(normalization S, normalizationMap S ⁻¹ᵁ U) →+* R' := (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne)).codRestrict R'.toSubring hBR
  let p : PrimeSpectrum Γ(normalization S, normalizationMap S ⁻¹ᵁ U) := ⟨Ideal.comap ψ (IsLocalRing.maximalIdeal R'), inferInstance⟩
  have hx' : hW.fromSpec p ∈ normalizationMap S ⁻¹ᵁ U := by
    have : hW.fromSpec p ∈ Set.range hW.fromSpec := ⟨p, rfl⟩
    rwa [hW.range_fromSpec] at this
  letI : Algebra Γ(normalization S, normalizationMap S ⁻¹ᵁ U) ((normalization S).presheaf.stalk (hW.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk (normalization S).presheaf ⟨_, hx'⟩
  have hloc' := hW.isLocalization_stalk' p hx'
  have hunit : ∀ t : Γ(normalization S, normalizationMap S ⁻¹ᵁ U),
      IsUnit (((normalization S).presheaf.germ _ _ hx').hom t) ↔ IsUnitIn R' (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t) := by
    intro t
    rw [show IsUnit (((normalization S).presheaf.germ _ _ hx').hom t) ↔ _ from
      @IsLocalization.AtPrime.isUnit_to_map_iff _ _ _ _ _ p.asIdeal _ hloc' t]
    rw [show IsUnitIn R' (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t) ↔ IsUnit (ψ t) from Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_iff_isUnit (ψ t)]
    show ¬ (ψ t ∈ IsLocalRing.maximalIdeal R') ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine ⟨hW.fromSpec p, le_antisymm (fun y hy => ?_) (fun y hy => ?_)⟩
  · obtain ⟨c, rfl⟩ := (mem_stalkSubalgebra_iff _).1 hy
    obtain ⟨b, t, ht, hct⟩ := exists_mul_germ_eq_germ hW hx' c
    have hu := (hunit t).1 ht
    have h2 := congrArg (stalkToField (normalizationModel M hNF) _) hct
    rw [map_mul, stalkToField_germ, stalkToField_germ] at h2
    rw [eq_div_of_mul_eq hu.2.1 h2, div_eq_mul_inv]
    exact mul_mem (hBR b) hu.2.2
  · obtain ⟨c, hc, d, hd, hud, rfl⟩ := hfrac y hy
    obtain ⟨m1, hm1, b1, hb1⟩ := exists_unit_mul_mem_normalizationModel_of_isIntegral M hNF hU hxU c (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.1 hc)
    obtain ⟨m2, hm2, b2, hb2⟩ := exists_unit_mul_mem_normalizationModel_of_isIntegral M hNF hU hxU d (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.1 hd)
    have hu1 : IsUnitIn (M.stalkSubalgebra x) (sectionsToField M hne m1) := by rw [← stalkToField_germ M hxU]; exact (isUnitIn_stalkToField_iff _ _).2 hm1
    have hu2 : IsUnitIn (M.stalkSubalgebra x) (sectionsToField M hne m2) := by rw [← stalkToField_germ M hxU]; exact (isUnitIn_stalkToField_iff _ _).2 hm2
    set t := b2 * ((normalizationMap S).app U).hom m1
    set n := b1 * ((normalizationMap S).app U).hom m2
    have ht : sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t = sectionsToField M hne m2 * d * sectionsToField M hne m1 := by
      rw [map_mul, sectionsToField_normalizationModel_app, ← hb2]
    have hn : sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) n = sectionsToField M hne m1 * c * sectionsToField M hne m2 := by
      rw [map_mul, sectionsToField_normalizationModel_app, ← hb1]
    have htu : IsUnitIn R' (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t) := by
      rw [ht]
      exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hdom.1 hu2) hud)
        (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hdom.1 hu1)
    have htu' : IsUnitIn ((normalizationModel M hNF).stalkSubalgebra (hW.fromSpec p)) (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t) := by
      rw [← stalkToField_germ (normalizationModel M hNF) hx']
      exact (isUnitIn_stalkToField_iff _ _).2 ((hunit t).2 htu)
    have hcd : c / d = sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) n * (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) t)⁻¹ := by
      rw [hn, ht, ← div_eq_mul_inv]
      have h1 := hu1.2.1
      have h2 := hu2.2.1
      have h3 := hud.2.1
      field_simp
    rw [hcd]
    exact mul_mem (sectionsToField_mem_normalizationModel_stalkSubalgebra M hNF hx' n) htu'.2.2

theorem isIntegrallyClosed_normalizationModel_stalkSubalgebra (x' : normalization S) : IsIntegrallyClosed ((normalizationModel M hNF).stalkSubalgebra x') := by
  obtain ⟨P, hP, he⟩ := normalizationModel_stalkSubalgebra_mem_spec M hNF x'
  have hN : ∀ z : K, IsIntegral ((normalizationModel M hNF).stalkSubalgebra x') z → z ∈ (normalizationModel M hNF).stalkSubalgebra x' := by
    rw [he]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_localizationAt_of_isIntegral hP (mem_normalization_of_isIntegral _)
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isIntegrallyClosed_of_isNormal (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra (isFractionSubalgebra_stalkSubalgebra _ x')) hN

theorem normalizationModel_stalkSubalgebra_eq_of_isIntegrallyClosed (x' : normalization S) (h : IsIntegrallyClosed (M.stalkSubalgebra (normalizationMap S x'))) : (normalizationModel M hNF).stalkSubalgebra x' = M.stalkSubalgebra (normalizationMap S x') := by
  have hn : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (M.stalkSubalgebra (normalizationMap S x')) = M.stalkSubalgebra (normalizationMap S x') := le_antisymm
    (fun z hz => mem_of_isIntegral_of_isIntegrallyClosed (isFractionSubalgebra_stalkSubalgebra M _) h z (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.1 hz))
    (fun z hz => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : M.stalkSubalgebra (normalizationMap S x')))))
  have := normalizationModel_stalkSubalgebra_mem_spec M hNF x'
  rw [hn] at this
  exact eq_of_mem_spec_of_dominates (isLocalSubalgebra_stalkSubalgebra M _) this (dominates_normalizationModel_stalkSubalgebra M hNF x')

theorem isIntegrallyClosed_sections_of_isIntegrallyClosed_stalkSubalgebra {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)
    (hV : ∀ x ∈ U, IsIntegrallyClosed (M.stalkSubalgebra x)) : IsIntegrallyClosed Γ(S, U) := by
  have : Nonempty U := ⟨⟨_, hne⟩⟩
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hpm => ?_
  let y : PrimeSpectrum Γ(S, U) := ⟨p, hpm.isPrime⟩
  have hy : hU.fromSpec y ∈ U := by
    have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at this
  letI : Algebra Γ(S, U) (S.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨_, hy⟩
  have hloc' := hU.isLocalization_stalk' y hy
  have : IsIntegrallyClosed (S.presheaf.stalk (hU.fromSpec y)) := (isIntegrallyClosed_stalk_iff_stalkSubalgebra M _).2 (hV _ hy)
  have hloc2 : IsLocalization p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) := hloc'
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

theorem isIso_normalizationMap_restrict_of_isIntegrallyClosed (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) (V : S.Opens) (hV : ∀ x ∈ V, IsIntegrallyClosed (M.stalkSubalgebra x)) : IsIso (normalizationMap S ∣_ V) := by
  have := isFinite_normalizationMap M hNF
  refine isIso_restrict_of_bijective_app (normalizationMap S) V fun U hU hUV => ?_
  by_cases hne : genericPoint S ∈ U
  · exact normalizationMap_app_bijective M hU hne (isIntegrallyClosed_sections_of_isIntegrallyClosed_stalkSubalgebra M hU hne fun x hx => hV x (hUV hx))
  · have hU0 : U = ⊥ := eq_bot_iff.2 fun x hx => (hne (genericPoint_mem_of_mem hx)).elim
    subst hU0
    have : Subsingleton Γ(normalization S, normalizationMap S ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(normalization S, ⊥))
    exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
universe v

theorem exists_normalizationModel_of_normalizationFinite (k : Type v) [Field k] (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) : ExistsNormalizationModel k := by
  intro K _ _ S _ M
  have := M.sep
  have : QuasiSeparatedSpace S := quasiSeparatedSpace_of_quasiSeparated M.s
  have := isFinite_normalizationMap M hNF
  refine ⟨Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels.normalization S, inferInstance, normalizationModel M hNF, normalizationMap S, inferInstance, fun x' a => normalizationFunctionFieldHom_stalkToFunctionField_stalkMap M x' a, ?_, dominates_normalizationModel_stalkSubalgebra M hNF,
    isIntegrallyClosed_normalizationModel_stalkSubalgebra M hNF, normalizationModel_stalkSubalgebra_eq_of_isIntegrallyClosed M hNF, isIso_normalizationMap_restrict_of_isIntegrallyClosed M hNF⟩
  ext R'
  constructor
  · rintro ⟨x', rfl⟩
    exact ⟨_, ⟨normalizationMap S x', rfl⟩, normalizationModel_stalkSubalgebra_mem_spec M hNF x', dominates_normalizationModel_stalkSubalgebra M hNF x'⟩
  · intro h
    obtain ⟨x', hx'⟩ := exists_normalizationModel_stalkSubalgebra_eq M hNF R' h
    exact ⟨x', hx'⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
