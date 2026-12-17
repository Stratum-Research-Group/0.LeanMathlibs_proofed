import Desingularization.SemistableReduction.SchemeModels.Normalization.StalksOfNormalizationModel
import Desingularization.SemistableReduction.FunctionFieldModels.IsoOfAffineOpens
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
open Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k)

private theorem isFractionRing_stalkSubalgebra {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M0 : FunctionFieldModel X k K) (x : X) : IsFractionRing (M0.stalkSubalgebra x) K := by
  have : FaithfulSMul (M0.stalkSubalgebra x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field _ K (fun z => ?_)
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have hne := genericPoint_mem_of_mem hxU
  have hmem : ∀ c, sectionsToField M0 hne c ∈ M0.stalkSubalgebra x := fun c => by
    rw [← stalkToField_germ M0 hxU c]
    exact stalkToField_mem_stalkSubalgebra M0 _
  obtain ⟨a, b, -, hz⟩ := exists_eq_div_sectionsToField M0 hne hU z
  exact ⟨⟨_, hmem a⟩, ⟨_, hmem b⟩, hz⟩

private theorem stalkSubalgebra_eq_localizationAt {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M0 : FunctionFieldModel X k K) {W : X.Opens} (hW : IsAffineOpen W) (hne : genericPoint X ∈ W)
    (A : Subalgebra k K) (hA : ∀ y : K, y ∈ A ↔ ∃ a, sectionsToField M0 hne a = y)
    (P : PrimeSpectrum Γ(X, W)) (hP : hW.fromSpec P ∈ W) (p : Ideal A) (hp : p.IsPrime)
    (hcond : ∀ (a : Γ(X, W)) (h : sectionsToField M0 hne a ∈ A), (⟨_, h⟩ : A) ∈ p ↔ a ∈ P.asIdeal) :
    M0.stalkSubalgebra (hW.fromSpec P) = LogRegularModels.localizationAt A p := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hW.fromSpec P, hP⟩
  have : IsLocalization P.asIdeal.primeCompl (X.presheaf.stalk (hW.fromSpec P)) := hW.isLocalization_stalk' P hP
  have hgerm : ∀ c : Γ(X, W), stalkToField M0 (hW.fromSpec P)
      (algebraMap Γ(X, W) (X.presheaf.stalk (hW.fromSpec P)) c) = sectionsToField M0 hne c :=
    fun c => stalkToField_germ M0 hP c
  have key : ∀ (a : Γ(X, W)) (b : P.asIdeal.primeCompl),
      stalkToField M0 (hW.fromSpec P) (IsLocalization.mk' (X.presheaf.stalk (hW.fromSpec P)) a b) =
        sectionsToField M0 hne a / sectionsToField M0 hne b := by
    intro a b
    have hb0 : sectionsToField M0 hne (b : Γ(X, W)) ≠ 0 := by
      intro h0
      apply b.2
      rw [sectionsToField_injective M0 hne (h0.trans (map_zero _).symm)]
      exact P.asIdeal.zero_mem
    rw [eq_div_iff hb0]
    have := congrArg (stalkToField M0 (hW.fromSpec P))
      (IsLocalization.mk'_spec (X.presheaf.stalk (hW.fromSpec P)) a b)
    rwa [map_mul, hgerm, hgerm] at this
  ext y
  rw [mem_stalkSubalgebra_iff, GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hp]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective P.asIdeal.primeCompl t
    exact ⟨⟨_, (hA _).2 ⟨a, rfl⟩⟩, ⟨_, (hA _).2 ⟨b, rfl⟩⟩, fun h => b.2 ((hcond _ _).1 h), key a b⟩
  · rintro ⟨a', b', hb', rfl⟩
    obtain ⟨a, ha⟩ := (hA a').1 a'.2
    obtain ⟨b, hbb⟩ := (hA b').1 b'.2
    have hbP : b ∉ P.asIdeal := by
      intro h
      apply hb'
      have h2 := (hcond b ((hA _).2 ⟨b, rfl⟩)).2 h
      have h3 : (⟨_, (hA _).2 ⟨b, rfl⟩⟩ : A) = b' := Subtype.ext hbb
      rwa [h3] at h2
    refine ⟨IsLocalization.mk' _ a (⟨b, hbP⟩ : P.asIdeal.primeCompl), ?_⟩
    rw [key]
    show sectionsToField M0 hne a / sectionsToField M0 hne b = _
    rw [ha, hbb]

private theorem aux_stalkSubalgebra_mem_spec {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M0 : FunctionFieldModel X k K) {W : X.Opens} (hW : IsAffineOpen W) (hne : genericPoint X ∈ W)
    (A : Subalgebra k K) (hA : ∀ y : K, y ∈ A ↔ ∃ a, sectionsToField M0 hne a = y)
    {x : X} (hx : x ∈ W) : M0.stalkSubalgebra x ∈ LogRegularModels.spec A := by
  have hψ : ∀ a, sectionsToField M0 hne a ∈ A := fun a => (hA _).2 ⟨a, rfl⟩
  let ψ : Γ(X, W) →+* A := (sectionsToField M0 hne).codRestrict A hψ
  have hbij : Function.Bijective ψ :=
    ⟨fun a b h => sectionsToField_injective M0 hne (congrArg Subtype.val h), fun a' => by
      obtain ⟨a, ha⟩ := (hA a').1 a'.2
      exact ⟨a, Subtype.ext ha⟩⟩
  let e := RingEquiv.ofBijective ψ hbij
  have hPx : hW.fromSpec (hW.primeIdealOf ⟨x, hx⟩) = x := hW.fromSpec_primeIdealOf ⟨x, hx⟩
  have hP : hW.fromSpec (hW.primeIdealOf ⟨x, hx⟩) ∈ W := by rw [hPx]; exact hx
  have h := stalkSubalgebra_eq_localizationAt M0 hW hne A hA (hW.primeIdealOf ⟨x, hx⟩) hP
    (Ideal.comap e.symm (hW.primeIdealOf ⟨x, hx⟩).asIdeal) inferInstance (fun a h => by
      have he : e.symm ⟨_, h⟩ = a := e.symm_apply_eq.2 rfl
      rw [Ideal.mem_comap, he])
  rw [hPx] at h
  exact ⟨_, inferInstance, h⟩

private theorem exists_stalkSubalgebra_eq_of_mem_spec {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M0 : FunctionFieldModel X k K) {W : X.Opens} (hW : IsAffineOpen W) (hne : genericPoint X ∈ W)
    (A : Subalgebra k K) (hA : ∀ y : K, y ∈ A ↔ ∃ a, sectionsToField M0 hne a = y)
    {R : Subalgebra k K} (hR : R ∈ LogRegularModels.spec A) : ∃ x ∈ W, M0.stalkSubalgebra x = R := by
  obtain ⟨p, hp, rfl⟩ := hR
  have hψ : ∀ a, sectionsToField M0 hne a ∈ A := fun a => (hA _).2 ⟨a, rfl⟩
  let ψ : Γ(X, W) →+* A := (sectionsToField M0 hne).codRestrict A hψ
  let P : PrimeSpectrum Γ(X, W) := ⟨Ideal.comap ψ p, Ideal.comap_isPrime _ _⟩
  have hP : hW.fromSpec P ∈ W := by
    show _ ∈ (W : Set X)
    rw [← hW.range_fromSpec]
    exact ⟨P, rfl⟩
  exact ⟨_, hP, stalkSubalgebra_eq_localizationAt M0 hW hne A hA P hP p hp (fun a h => Iff.rfl)⟩

private theorem aux_dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : LogRegularModels.Dominates R₁ R₂)
    (h₂ : LogRegularModels.Dominates R₂ R₃) : LogRegularModels.Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem exists_stalkSubalgebra_eq_of_mem_normalization (R' : Subalgebra k K) (hR' : R' ∈ Desingularization.SemistableReduction.SchemeModels.normalization M.spaceOfStalks) : ∃ x', (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x' = R' := by
  obtain ⟨R, ⟨x, rfl⟩, hspec, hdom⟩ := hR'
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.Opens) from trivial)
  have hne := genericPoint_mem_of_mem hxU
  have := isFinite_fromNormalization M hNF
  have hW : IsAffineOpen (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S ⁻¹ᵁ U) :=
    hU.preimage _
  have hne' := genericPoint_normalization_mem_preimage hne
  obtain ⟨A', hA', -⟩ := exists_fg_range_sectionsToField (normalizationModel M hNF) hne' hW
  obtain ⟨A0, hA0, -⟩ := exists_fg_range_sectionsToField M hne hU
  have hNle : LogRegularModels.normalization (M.stalkSubalgebra x) ≤ R' :=
    BirationalAlgebra.Localizations.le_of_mem_spec hspec
  have hA'le : A' ≤ R' := by
    intro z hz
    obtain ⟨b, rfl⟩ := (hA' z).1 hz
    apply hNle
    rw [GermFamilies.ResolutionHypotheses.mem_normalization_iff]
    exact integral_mem_stalkSubalgebra_normalization M hxU _
      (isIntegral_sectionsToField_normalizationModel M hNF hne hU b)
  have hR'loc : BirationalAlgebra.IsLocalSubalgebra R' :=
    (BirationalAlgebra.Localizations.mem_spec_iff.1 hspec).1
  obtain ⟨R0, ⟨hR0, hdom0⟩, -⟩ := BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hR'loc hA'le
  obtain ⟨x', hx'W, hx'⟩ := exists_stalkSubalgebra_eq_of_mem_spec (normalizationModel M hNF) hW hne' A' hA' hR0
  have hdom' : LogRegularModels.Dominates R' ((normalizationModel M hNF).stalkSubalgebra x') := by
    rw [hx']; exact hdom0
  have hfx : Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x' ∈ U := hx'W
  have hsx := aux_stalkSubalgebra_mem_spec M hU hne A0 hA0 hxU
  have hsfx := aux_stalkSubalgebra_mem_spec M hU hne A0 hA0 hfx
  have hA0le : A0 ≤ R' := (BirationalAlgebra.Localizations.le_of_mem_spec hsx).trans hdom.1
  have heq := (BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hR'loc hA0le).unique
    ⟨hsfx, aux_dominates_trans hdom' (dominates_normalizationModel M hNF x')⟩ ⟨hsx, hdom⟩
  refine ⟨x', ?_⟩
  have h1 := stalkSubalgebra_normalizationModel_mem_spec M hNF x'
  rw [heq] at h1
  exact (BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hR'loc hNle).unique
    ⟨h1, hdom'⟩ ⟨hspec, le_rfl, subset_rfl⟩

theorem isIntegrallyClosed_stalkSubalgebra_normalizationModel (x' : Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) : IsIntegrallyClosed ((Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x') := by
  have hmem := stalkSubalgebra_normalizationModel_mem_spec M hNF x'
  have := isFractionRing_stalkSubalgebra (normalizationModel M hNF) x'
  refine BirationalAlgebra.Localizations.isIntegrallyClosed_of_isNormal inferInstance ?_
  obtain ⟨p, hp, hEq⟩ := hmem
  intro z hz
  rw [hEq] at hz ⊢
  exact GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hp
    (mem_normalize_of_isIntegral _) z hz

theorem stalkSubalgebra_normalizationModel_eq_of_isIntegrallyClosed (x' : Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S) (h : IsIntegrallyClosed (M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x'))) : (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).stalkSubalgebra x' = M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x') := by
  have := h
  have := isFractionRing_stalkSubalgebra M (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')
  have hN : LogRegularModels.normalization (M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x')) =
      M.stalkSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S x') := by
    apply le_antisymm
    · intro z hz
      rw [GermFamilies.ResolutionHypotheses.mem_normalization_iff] at hz
      obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hz
      exact y.2
    · intro z hz
      rw [GermFamilies.ResolutionHypotheses.mem_normalization_iff]
      exact (isIntegral_algebraMap : _root_.IsIntegral _ (algebraMap _ K (⟨z, hz⟩ : M.stalkSubalgebra _)))
  have h1 := stalkSubalgebra_normalizationModel_mem_spec M hNF x'
  rw [hN] at h1
  exact eq_of_mem_spec_of_dominates (isLocalSubalgebra_stalkSubalgebra M _) h1
    (dominates_normalizationModel M hNF x')

theorem isIntegrallyClosed_sections_of_forall {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)
    (hV : ∀ x ∈ U, IsIntegrallyClosed (M.stalkSubalgebra x)) : IsIntegrallyClosed Γ(S, U) := by
  have : Nonempty U := ⟨⟨_, hne⟩⟩
  refine IsIntegrallyClosed.of_localization_maximal (fun p _ hp => ?_)
  let y : PrimeSpectrum Γ(S, U) := ⟨p, hp.isPrime⟩
  have hy : hU.fromSpec y ∈ U := by
    show _ ∈ (U : Set S)
    rw [← hU.range_fromSpec]
    exact ⟨y, rfl⟩
  let _ := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨hU.fromSpec y, hy⟩
  have : IsLocalization p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) := hU.isLocalization_stalk' y hy
  have : IsIntegrallyClosed (S.presheaf.stalk (hU.fromSpec y)) :=
    (isIntegrallyClosed_stalk_iff M _).2 (hV _ hy)
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (S.presheaf.stalk (hU.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

theorem isIso_fromNormalization_restrict (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (V : S.Opens) (hV : ∀ x ∈ V, IsIntegrallyClosed (M.stalkSubalgebra x)) : IsIso (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S ∣_ V) := by
  have := isFinite_fromNormalization M hNF
  refine isIso_restrict_of_bijective_app _ V (fun U hU hUV => ?_)
  by_cases hne : genericPoint S ∈ U
  · exact bijective_fromNormalization_app_of_isIntegrallyClosed M hU hne
      (isIntegrallyClosed_sections_of_forall M hU hne (fun x hx => hV x (hUV hx)))
  · have hU0 : U = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      exact (hne (genericPoint_mem_of_mem hx)).elim
    subst hU0
    have h1 : Subsingleton Γ(S, (⊥ : S.Opens)) :=
      CommRingCat.subsingleton_of_isTerminal (TopCat.Sheaf.isTerminalOfEmpty S.sheaf)
    have h2 : Subsingleton Γ(Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S,
        Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S ⁻¹ᵁ ⊥) :=
      CommRingCat.subsingleton_of_isTerminal
        (TopCat.Sheaf.isTerminalOfEqEmpty (Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S).sheaf
          (Scheme.Hom.preimage_bot _))
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

end Desingularization.SemistableReduction.SchemeModels.Normalization

namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations _root_.Desingularization.SemistableReduction.SchemeModels.Normalization
universe v

theorem existsNormalizationModelIsoOverNormalLocus (k : Type v) [Field k] (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k := by
  intro K _ _ S _ M
  have : QuasiSeparatedSpace S := by
    have := M.sep
    exact quasiSeparatedSpace_of_quasiSeparated M.s
  refine ⟨Desingularization.SemistableReduction.SchemeModels.Normalization.normalization S, inferInstance,
    normalizationModel M hNF, Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S,
    ?_, ?_, ?_, dominates_normalizationModel M hNF, isIntegrallyClosed_stalkSubalgebra_normalizationModel M hNF,
    stalkSubalgebra_normalizationModel_eq_of_isIntegrallyClosed M hNF,
    fun V hV => isIso_fromNormalization_restrict M hNF V hV⟩
  · have := isFinite_fromNormalization M hNF
    infer_instance
  · intro x' a
    exact normalizationFunctionFieldToField_stalkMap M x' a
  · ext R'
    constructor
    · rintro ⟨x', rfl⟩
      exact ⟨_, ⟨_, rfl⟩, stalkSubalgebra_normalizationModel_mem_spec M hNF x', dominates_normalizationModel M hNF x'⟩
    · intro h
      exact exists_stalkSubalgebra_eq_of_mem_normalization M hNF R' h

end Desingularization.SemistableReduction.SchemeModels
