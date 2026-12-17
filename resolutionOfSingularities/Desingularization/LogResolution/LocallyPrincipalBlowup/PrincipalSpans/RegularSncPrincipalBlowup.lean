import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIso
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBounds
import Desingularization.LogResolution.RegularSystemMonomials.AffinePrincipalOpens
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularSncBlowupProperties
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationGenerators
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModel
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.ChartSubalgebra
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphism
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebra
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionField
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.AgreementWithBlowup
import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.SingletonSpanDomination
import Desingularization.SemistableReduction.SchemeModels.Normalization.IsoOverNormalLocus
import Desingularization.SemistableReduction.SchemeModels.Normalization.StalksOfNormalizationModel
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfCoherentIdeal
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularSncBlowupProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.LocallyPrincipalBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

namespace PrincipalSpans
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_spanIn_singleton {R : Subalgebra k K} (g : K) :
    (Submodule.span R (_root_.Desingularization.LogRegularModels.spanIn R {g}) : Submodule R K) = Submodule.span R {g} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.span_eq _

theorem powIdeal_eq_spanIn_pow {R : Subalgebra k K} (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {g : K} (h : I R = _root_.Desingularization.LogRegularModels.spanIn R {g}) (n : ℕ) :
    Desingularization.SemistableReduction.BallPresentations.powIdeal I n R = _root_.Desingularization.LogRegularModels.spanIn R {g ^ n} := by
  unfold Desingularization.SemistableReduction.BallPresentations.powIdeal
  rw [h, Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.span_spanIn_singleton, Submodule.span_pow, Set.singleton_pow]
  rfl

theorem spanIn_products_spanIn_singleton {R : Subalgebra k K} {p q : K} :
    _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.spanIn R {p}, ∃ b ∈ _root_.Desingularization.LogRegularModels.spanIn R {q}, f = a * b} = _root_.Desingularization.LogRegularModels.spanIn R {p * q} := by
  show ((Submodule.span R {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.spanIn R {p}, ∃ b ∈ _root_.Desingularization.LogRegularModels.spanIn R {q}, f = a * b} : Submodule R K) : Set K) =
    ((Submodule.span R {p * q} : Submodule R K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hb
    refine Submodule.mem_span_singleton.2 ⟨r * r', ?_⟩
    simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨p, Submodule.subset_span rfl, q, Submodule.subset_span rfl, rfl⟩

theorem mulIdeal_powIdeal_integralClosureIdeal_eq_spanIn [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) (I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {g₁ g₂ : K}
    (h₁ : I R = _root_.Desingularization.LogRegularModels.spanIn R {g₁}) (h₂ : J R = _root_.Desingularization.LogRegularModels.spanIn R {g₂}) (s d : ℕ) :
    Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal I s) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d)) R = _root_.Desingularization.LogRegularModels.spanIn R {g₁ ^ s * g₂ ^ d} := by
  have hicl : Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d) R = _root_.Desingularization.LogRegularModels.spanIn R {g₂ ^ d} := by
    show _root_.Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.SemistableReduction.BallPresentations.powIdeal J d R) = _
    rw [Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.powIdeal_eq_spanIn_pow J h₂ d, (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).span.2.1, (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).princ hN]
  show _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I s R, ∃ b ∈ Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d) R, f = a * b} = _
  rw [hicl, Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.powIdeal_eq_spanIn_pow I h₁ s, Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.spanIn_products_spanIn_singleton]

theorem ideal_span_eq_of_spanIn_image_eq {R : Subalgebra k K} (T₁ T₂ : Set R)
    (h : _root_.Desingularization.LogRegularModels.spanIn R (Subtype.val '' T₁) = _root_.Desingularization.LogRegularModels.spanIn R (Subtype.val '' T₂)) : Ideal.span T₁ = Ideal.span T₂ := by
  apply Submodule.map_injective_of_injective (f := Algebra.linearMap R K) Subtype.val_injective
  show Submodule.map _ (Submodule.span R T₁) = Submodule.map _ (Submodule.span R T₂)
  rw [Submodule.map_span, Submodule.map_span]
  exact SetLike.coe_injective h

variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K)

theorem stalkSubalgebra_spanIn_eq_of_ideal_eq (I : X₀.IdealSheafData) (U : X₀.affineOpens) {x : X₀} (hx : x ∈ (U : X₀.Opens))
    (hη : genericPoint X₀ ∈ (U : X₀.Opens)) {g : K} (hg : g ∈ M₀.stalkSubalgebra x)
    (h : _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M₀ (U : X₀.Opens) hη '' (I.ideal U : Set Γ(X₀, (U : X₀.Opens)))) =
      _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) {g}) :
    Ideal.span ((X₀.presheaf.germ (U : X₀.Opens) x hx).hom '' (I.ideal U : Set Γ(X₀, (U : X₀.Opens)))) =
      Ideal.span {(Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M₀ x).symm ⟨g, hg⟩} := by
  set e := Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M₀ x
  have h2 : Ideal.span ((e : X₀.presheaf.stalk x →+* M₀.stalkSubalgebra x) ''
      ((X₀.presheaf.germ (U : X₀.Opens) x hx).hom '' (I.ideal U : Set Γ(X₀, (U : X₀.Opens))))) =
      Ideal.span {(⟨g, hg⟩ : M₀.stalkSubalgebra x)} := by
    refine Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.ideal_span_eq_of_spanIn_image_eq _ _ ?_
    rw [Set.image_singleton]
    convert h using 2
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun a _ => ?_
    exact Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField_germ M₀ (U : X₀.Opens) x hx a
  have h3 := congrArg (Ideal.map (e.symm : M₀.stalkSubalgebra x →+* X₀.presheaf.stalk x)) h2
  rw [Ideal.map_span, Ideal.map_span, Set.image_image, Set.image_singleton] at h3
  simpa using h3

end PrincipalSpans

open Desingularization.SemistableReduction.RegularSncBlowups Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup PrincipalSpans in
theorem exists_normalizedBlowup_regular_snc_principal (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hCore : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SpecBlowupChartMemNormalizedChart k) (hCond : _root_.Desingularization.SemistableReduction.RegularSncBlowups.ConductorContainsPow k)
    (hRed : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.BlowupChartLocalToGlobal k) (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hMap : _root_.Desingularization.SemistableReduction.RegularSncBlowups.PushforwardIdealEqSpan k) (hIA : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealOfIdealSheafEqSpanSections k) {K : Type u} [Field K]
    [Algebra k K] {X₀ : Scheme.{u}} [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k)
    (I₀ : X₀.IdealSheafData) (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hgen : genericPoint X₀ ∉ I₀.support) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J)
    (hreg : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsRegularLocalRing R')
    (hPr : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R')
    (hone : ∀ R ∈ (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R)
    (Gm : Set X₀) (hGm : ∀ x ∈ Gm, IsRegularLocalRing (X₀.presheaf.stalk x) ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (M₀.idealOfIdealSheaf I₀) (M₀.stalkSubalgebra x) ∧
      M₀.stalkSubalgebra x ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J) :
    ∃ (a : X₀.IdealSheafData) (W : Scheme.{u}) (_ : IsIntegral W) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (π : W ⟶ X₀),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ (a.support : Set X₀) ⊆ I₀.support ∧ Desingularization.SemistableReduction.SchemeModels.IsCompatible M₀ M' π ∧
      (∀ w, M'.stalkSubalgebra w ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J) ∧ (∀ w, _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧ IsIso (π ∣_ _root_.Desingularization.SemistableReduction.RegularSncBlowups.supportCompl I₀) ∧
      IsIso (π ∣_ Desingularization.LogResolution.LocallyPrincipalBlowup.effectiveCartierLocus a) ∧ Gm ⊆ Desingularization.LogResolution.LocallyPrincipalBlowup.effectiveCartierLocus a := by
  have := M₀.qc
  have := M₀.ft
  have hN : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian M₀.s
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace M₀.s
  have hchG := Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts.exists_chartWithIdealBound_mem M₀ hNF hIA hCond I₀ I₀ hnr hgen subset_rfl J hJ
  have hch : ∀ y : X₀, ∃ ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀, y ∈ (ch.U : X₀.Opens) := fun y =>
    let ⟨ch, h⟩ := hchG y; ⟨ch.toGeneratorChart, h⟩
  obtain ⟨s, d, hd0, hu⟩ := Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts.exists_uniform_bounds_chartWithIdealBound M₀ hchG
  have hJb := Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.isCoherentIdeal_powMulIntegralClosurePowIdeal hV hJ hch s d
  set a := (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealSheafOfCoherentIdeal (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF) hV hJb).map (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization X₀) with ha_def
  have h1 : ∀ y, y ∉ I₀.support → (1 : K) ∈ M₀.idealOfIdealSheaf a (M₀.stalkSubalgebra y) := by
    intro y hy
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    rw [Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.idealOfIdealSheaf_pushforward_eq_spanIn hBg hMap hV hJb ch.toGeneratorChart hs hyc]
    exact Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts.one_mem_spanIn_productGenerators_of_not_mem_support hBg hV hnr hone ch.toGeneratorChart s d hyc hy
  have hsupp : ∀ y ∈ a.support, y ∈ I₀.support := fun y hy =>
    by_contra fun hn => Desingularization.SemistableReduction.SchemeModels.notMemSupportOfOneMemIdeal k K X₀ M₀ a y (h1 y hn) hy
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj a
  have hprop : IsProper (Desingularization.Blowup.blowup.proj a) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hsupp' : (a.support : Set X₀) ≠ Set.univ := fun h =>
    hgen (hsupp _ (by rw [← SetLike.mem_coe, h]; trivial))
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X₀ (Desingularization.Blowup.blowup a) (Desingularization.Blowup.blowup.proj a) a hf hsupp'
  have := hint
  have := hiso
  have hDU := Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k
  have hPL := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k
  have hnbl : ∀ w, (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0).stalkSubalgebra w ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J := by
    intro w
    obtain ⟨R, ⟨y, rfl⟩, j, hj, hj0, hT, -⟩ := Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.space_modelOfBirational_subset_blowup M₀ _ U0 hU0 hDU hPL a hf ⟨w, rfl⟩
    obtain ⟨ch, hyc, hs, hd⟩ := hu y
    exact Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.mem_normalizedBlowup_of_mem_spec_adjoin_div hRed hCore hV hPr ch.toGeneratorChart hs hd hd0 hyc (Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.idealOfIdealSheaf_pushforward_eq_spanIn hBg hMap hV hJb ch.toGeneratorChart hs hyc) hj hj0 hT
  have hGm' : Gm ⊆ Desingularization.LogResolution.LocallyPrincipalBlowup.effectiveCartierLocus a := by
    intro x hx
    obtain ⟨hrx, -, hxn⟩ := hGm x hx
    obtain ⟨ch, hxc, hs, -⟩ := hu x
    have hic : IsIntegrallyClosed (M₀.stalkSubalgebra x) :=
      Desingularization.SemistableReduction.SchemeModels.isIntegrallyClosed_of_isRegular k K X₀ M₀ x ((Desingularization.SemistableReduction.SchemeModels.stalkRegularIntegrallyClosedIff k K X₀ M₀ x).1.mp hrx)
    have hNor : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (M₀.stalkSubalgebra x) := Desingularization.SemistableReduction.SchemeModels.Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Desingularization.SemistableReduction.SchemeModels.Normalization.spansFractionField_stalkSubalgebra M₀ x) hic
    have hnorm : _root_.Desingularization.LogRegularModels.normalization (M₀.stalkSubalgebra x) = M₀.stalkSubalgebra x :=
      le_antisymm (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.normalization_le le_rfl hNor) (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _)
    have hloc := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k K X₀ M₀ x
    obtain ⟨x', hx'⟩ := Desingularization.SemistableReduction.SchemeModels.Normalization.exists_stalkSubalgebra_eq_of_mem_normalization M₀ hNF (M₀.stalkSubalgebra x)
      ⟨M₀.stalkSubalgebra x, ⟨x, rfl⟩, by rw [hnorm]; exact hloc, Desingularization.SemistableReduction.SchemeModels.Domination.dominates_refl _⟩
    have hfx : Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization X₀ x' = x := by
      have h := Desingularization.SemistableReduction.SchemeModels.Normalization.dominates_normalizationModel M₀ hNF x'
      rw [hx'] at h
      exact (Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k K X₀ M₀ (M₀.stalkSubalgebra x) x _ hloc (Desingularization.SemistableReduction.SchemeModels.Domination.dominates_refl _) h).symm
    have hE := Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.powMulIntegralClosurePowIdeal_stalk_eq_spanIn hBg hV ch.toGeneratorChart s d x' (hfx ▸ hxc)
    rw [hx'] at hE
    have hRN : M₀.stalkSubalgebra x ∈ (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks := ⟨x', hx'⟩
    obtain ⟨g₁, hg₁⟩ := hPr _ hxn
    obtain ⟨g₂, hg₂⟩ := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hV hJ).2.2.1 _ hxn
    rw [Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem hV hJ hRN] at hg₂
    have hJp : Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.powMulIntegralClosurePowIdeal M₀ I₀ J s d (M₀.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) {g₁ ^ s * g₂ ^ d} :=
      Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.mulIdeal_powIdeal_integralClosureIdeal_eq_spanIn hNor _ _ hg₁ hg₂ s d
    have haU := hIA X₀ M₀ a ch.U ch.hη x hxc
    rw [Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.idealOfIdealSheaf_pushforward_eq_spanIn hBg hMap hV hJb ch.toGeneratorChart hs hxc, ← hE, hJp] at haU
    set g := g₁ ^ s * g₂ ^ d
    have hgR : g ∈ M₀.stalkSubalgebra x := by
      have hgE : g ∈ _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) (ch.toGeneratorChart.generatorProducts s d) := by
        rw [← hE, hJp]; exact Submodule.subset_span rfl
      exact Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_subset ((Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.generatorProducts_subset_sectionsSubalgebra ch.toGeneratorChart hs).trans (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra_le_stalkSubalgebra M₀ hxc)) hgE
    have hst := Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.stalkSubalgebra_spanIn_eq_of_ideal_eq M₀ a ch.U hxc ch.hη hgR haU.symm
    obtain ⟨U', hU', f, hfa, -⟩ := Desingularization.LogResolution.RegularSystemMonomials.exists_affineOpen_ideal_eq_span_singleton a x ch.U hxc _ hst
    refine ⟨U', f, hU', ?_, hfa⟩
    have : Nonempty (U' : X₀.Opens) := ⟨⟨x, hU'⟩⟩
    refine mem_nonZeroDivisors_of_ne_zero fun hf0 => ?_
    have hη' : genericPoint X₀ ∈ (U' : X₀.Opens) := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hU'
    have h1g := h1 (genericPoint X₀) hgen
    rw [hIA X₀ M₀ a U' hη' (genericPoint X₀) hη', hfa, hf0, Ideal.span_singleton_eq_bot.2 rfl] at h1g
    simp [_root_.Desingularization.LogRegularModels.spanIn] at h1g
  refine ⟨a, Desingularization.Blowup.blowup a, hint, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0, Desingularization.Blowup.blowup.proj a,
    hf, fun y hy => hsupp y hy, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.compat_modelOfBirational M₀ _ U0 hU0, hnbl, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.dominates_modelOfBirational M₀ _ U0 hU0, fun w => ?_, hprop,
    Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.isIso_restrict_of_one_mem M₀ _ hDU hPL a hf (Desingularization.SemistableReduction.RegularSncBlowups.supportCompl I₀) (fun x hx => h1 x hx), Desingularization.LogResolution.LocallyPrincipalBlowup.isIso_restrict_locus_of_isBlowupAlongIdealSheaf _ a hf, hGm'⟩
  exact (Desingularization.SemistableReduction.SchemeModels.stalkRegularIntegrallyClosedIff k K _ _ w).1.mpr (hreg _ (hnbl w))

end Desingularization.LogResolution.LocallyPrincipalBlowup
