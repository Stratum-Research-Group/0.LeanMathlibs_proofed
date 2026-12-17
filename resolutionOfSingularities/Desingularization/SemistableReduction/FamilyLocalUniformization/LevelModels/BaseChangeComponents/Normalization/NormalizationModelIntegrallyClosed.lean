import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.Normalization.NormalizationModelDominates
import Desingularization.SemistableReduction.FunctionFieldModels.IsoOfAffineOpens
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (hNF : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.IsFiniteIntegralClosure M)

theorem exists_stalkSubalgebra_normalizationModel_eq (R' : Subalgebra k K) (hR' : R' ∈ Desingularization.SemistableReduction.SchemeModels.normalization M.toModelSpace) : ∃ x', (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF).stalkSubalgebra x' = R' := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isFinite_fromNormalization M hNF
  obtain ⟨_, ⟨x, rfl⟩, hsp, hdom⟩ := hR'
  obtain ⟨hloc, hle, hfrac⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hsp
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hne := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_mem_of_mem hxU
  have hW : IsAffineOpen (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U) := hU.preimage (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S)
  have : IsLocalRing R' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.1 hloc
  have hBR : ∀ b : Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) b ∈ R' := fun b =>
    hle (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isIntegral_stalkSubalgebra_of_isIntegral_sections M hxU _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isIntegral_sections_normalization M hNF hne hU b)))
  let ψ : Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U) →+* R' := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne)).codRestrict R'.toSubring hBR
  let p : PrimeSpectrum Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U) := ⟨Ideal.comap ψ (IsLocalRing.maximalIdeal R'), inferInstance⟩
  have hx' : hW.fromSpec p ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U := by
    have : hW.fromSpec p ∈ Set.range hW.fromSpec := ⟨p, rfl⟩
    rwa [hW.range_fromSpec] at this
  letI : Algebra Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U) ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.stalk (hW.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf ⟨_, hx'⟩
  have hloc' := hW.isLocalization_stalk' p hx'
  have hunit : ∀ t : Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ U),
      IsUnit (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.germ _ _ hx').hom t) ↔ Desingularization.LogRegularModels.IsUnitIn R' (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) t) := by
    intro t
    rw [show IsUnit (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S).presheaf.germ _ _ hx').hom t) ↔ _ from
      @IsLocalization.AtPrime.isUnit_to_map_iff _ _ _ _ _ p.asIdeal _ hloc' t]
    rw [show Desingularization.LogRegularModels.IsUnitIn R' (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) t) ↔ IsUnit (ψ t) from Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_coe_iff (ψ t)]
    show ¬ (ψ t ∈ IsLocalRing.maximalIdeal R') ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine ⟨hW.fromSpec p, le_antisymm (fun y hy => ?_) (fun y hy => ?_)⟩
  · obtain ⟨c, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.mem_stalkSubalgebra_iff _).1 hy
    obtain ⟨b, t, ht, hct⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.exists_mul_germ_eq_germ hW hx' c
    have hu := (hunit t).1 ht
    have h2 := congrArg (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) _) hct
    rw [map_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_germ, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_germ] at h2
    rw [eq_div_of_mul_eq hu.2.1 h2, div_eq_mul_inv]
    exact mul_mem (hBR b) hu.2.2
  · obtain ⟨c, hc, d, hd, hud, rfl⟩ := hfrac y hy
    obtain ⟨m1, hm1, b1, hb1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.exists_isUnit_germ_mul_eq_sectionsToField M hNF hU hxU c (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 hc)
    obtain ⟨m2, hm2, b2, hb2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.exists_isUnit_germ_mul_eq_sectionsToField M hNF hU hxU d (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 hd)
    have hu1 : Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne m1) := by rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_germ M hxU]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isUnitIn_stalkHom_iff _ _).2 hm1
    have hu2 : Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne m2) := by rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_germ M hxU]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isUnitIn_stalkHom_iff _ _).2 hm2
    set t := b2 * ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).app U).hom m1
    set n := b1 * ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S).app U).hom m2
    have ht : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) t = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne m2 * d * Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne m1 := by
      rw [map_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField_normalizationModel_app, ← hb2]
    have hn : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) n = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne m1 * c * Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne m2 := by
      rw [map_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField_normalizationModel_app, ← hb1]
    have htu : Desingularization.LogRegularModels.IsUnitIn R' (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) t) := by
      rw [ht]
      exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hdom.1 hu2) hud)
        (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hdom.1 hu1)
    have htu' : Desingularization.LogRegularModels.IsUnitIn ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF).stalkSubalgebra (hW.fromSpec p)) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) t) := by
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_germ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) hx']
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isUnitIn_stalkHom_iff _ _).2 ((hunit t).2 htu)
    have hcd : c / d = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) n * (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_normalization_mem_preimage hne) t)⁻¹ := by
      rw [hn, ht, ← div_eq_mul_inv]
      have h1 := hu1.2.1
      have h2 := hu2.2.1
      have h3 := hud.2.1
      field_simp
    rw [hcd]
    exact mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField_normalizationModel_mem M hNF hx' n) htu'.2.2

theorem isIntegrallyClosed_normalizationModel (x' : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S) : IsIntegrallyClosed ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF).stalkSubalgebra x') := by
  obtain ⟨P, hP, he⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkSubalgebra_normalizationModel_mem_spec M hNF x'
  have hN : ∀ z : K, IsIntegral ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF).stalkSubalgebra x') z → z ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF).stalkSubalgebra x' := by
    rw [he]
    exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hP (Desingularization.SemistableReduction.SchemeModels.Normalization.mem_normalize_of_isIntegral _)
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isIntegrallyClosed_of_isNormal (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.spansFractionField_stalkSubalgebra _ x')) hN

theorem isIntegrallyClosed_sections_of_forall_mem {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)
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
  have : IsIntegrallyClosed (S.presheaf.stalk (hU.fromSpec y)) := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isIntegrallyClosed_stalk_iff_stalkSubalgebra M _).2 (hV _ hy)
  have hloc2 : IsLocalization p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) := hloc'
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

theorem isIso_fromNormalization_restrict (hNF : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.IsFiniteIntegralClosure M) (V : S.Opens) (hV : ∀ x ∈ V, IsIntegrallyClosed (M.stalkSubalgebra x)) : IsIso (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ∣_ V) := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isFinite_fromNormalization M hNF
  refine Desingularization.SemistableReduction.SchemeModels.Normalization.isIso_restrict_of_bijective_app (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S) V fun U hU hUV => ?_
  by_cases hne : genericPoint S ∈ U
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization_app_bijective_of_isIntegrallyClosed M hU hne (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isIntegrallyClosed_sections_of_forall_mem M hU hne fun x hx => hV x (hUV hx))
  · have hU0 : U = ⊥ := eq_bot_iff.2 fun x hx => (hne (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.genericPoint_mem_of_mem hx)).elim
    subst hU0
    have : Subsingleton Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, ⊥))
    exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe v

theorem exists_finite_normalization_of_isFiniteIntegralClosure {k K : Type v} [Field k] [Field K] [Algebra k K] (S : Scheme.{v}) [IsIntegral S] [QuasiSeparatedSpace S]
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K) (hNF : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.IsFiniteIntegralClosure M) :
    ∃ (Zn : Scheme.{v}) (_ : IsIntegral Zn) (Mn : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField Zn k K) (ν : Zn ⟶ S),
      IsFinite ν ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCompatibleWithFunctionFields M Mn ν ∧ Mn.toModelSpace = Desingularization.SemistableReduction.SchemeModels.normalization M.toModelSpace ∧ (∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) ∧
      ∀ V : S.Opens, (∀ x ∈ V, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsIso (ν ∣_ V) := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isFinite_fromNormalization M hNF
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalization S, inferInstance, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationModel M hNF, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S, inferInstance, fun x' a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.normalizationFunctionFieldHom_stalkToFunctionField_stalkMap M x' a, ?_,
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isIntegrallyClosed_normalizationModel M hNF, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isIso_fromNormalization_restrict M hNF⟩
  ext R'
  constructor
  · rintro ⟨x', rfl⟩
    exact ⟨_, ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.fromNormalization S x', rfl⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkSubalgebra_normalizationModel_mem_spec M hNF x', Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.dominates_normalizationModel M hNF x'⟩
  · intro h
    obtain ⟨x', hx'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.exists_stalkSubalgebra_normalizationModel_eq M hNF R' h
    exact ⟨x', hx'⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
