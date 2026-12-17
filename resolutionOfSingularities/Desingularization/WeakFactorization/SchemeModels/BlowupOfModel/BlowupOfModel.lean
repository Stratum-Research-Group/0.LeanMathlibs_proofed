import Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.RegularSncPrincipalBlowup
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.SpecBlowupChart
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.Conductor
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.BlowupChartLocalToGlobal
import Desingularization.SemistableReduction.RegularSncBlowups.PushforwardIdeals
import Desingularization.SemistableReduction.RegularSncBlowups.IdealOfAffineSections
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafPullback
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModel
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfCoherentIdeal
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.SchemeModels.Normalization.IsoOverNormalLocus
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.WeakFactorization.SchemeModels.SchemeRealizationConditions
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.BlowupChartLocalToGlobal
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationGenerators
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.SpecBlowupChart
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.AgreementWithBlowup
import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.SingletonSpanDomination
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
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
namespace Desingularization.WeakFactorization.SchemeModels
open AlgebraicGeometry CategoryTheory
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

namespace BlowupOfModel
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_mul_pow_eq_of_principal [Desingularization.PerfectBaseField k] {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (P J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    {R R0 : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) (hR0 : R0 ∈ W) (hd : _root_.Desingularization.LogRegularModels.Dominates R R0)
    {g : K} (hP : _root_.Desingularization.LogRegularModels.pullback W P R = _root_.Desingularization.LogRegularModels.spanIn R {g}) (hJ : _root_.Desingularization.LogRegularModels.pullback W J R = _root_.Desingularization.LogRegularModels.spanIn R {g}) (s d : ℕ) :
    _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal P s) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d)) R0) = _root_.Desingularization.LogRegularModels.spanIn R {g ^ s * g ^ d} := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hex : ∃ R1 ∈ W, _root_.Desingularization.LogRegularModels.Dominates R R1 := ⟨R0, hR0, hd⟩
  rw [← Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hW hR hR0 hd, (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.pull_mulIdeal_addIdeal_powIdeal hB hG hV (I := Desingularization.SemistableReduction.BallPresentations.powIdeal P s) (J := Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d)) hW hR hex).1]
  have h1 : _root_.Desingularization.LogRegularModels.pullback W (Desingularization.SemistableReduction.BallPresentations.powIdeal P s) R = _root_.Desingularization.LogRegularModels.spanIn R {g ^ s} := by
    rw [(Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.pull_mulIdeal_addIdeal_powIdeal hB hG hV (I := P) (J := P) hW hR hex).2.2 s]
    exact Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.powIdeal_eq_spanIn_pow _ hP s
  have hpd : _root_.Desingularization.LogRegularModels.pullback W (Desingularization.SemistableReduction.BallPresentations.powIdeal J d) R = _root_.Desingularization.LogRegularModels.spanIn R {g ^ d} := by
    rw [(Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.pull_mulIdeal_addIdeal_powIdeal hB hG hV (I := J) (J := J) hW hR hex).2.2 d]
    exact Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.powIdeal_eq_spanIn_pow _ hJ d
  have hpd' : _root_.Desingularization.LogRegularModels.pullback W (Desingularization.SemistableReduction.BallPresentations.powIdeal J d) R = _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallPresentations.powIdeal J d R0) := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hW hR hR0 hd
  have h2 : _root_.Desingularization.LogRegularModels.pullback W (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d)) R = _root_.Desingularization.LogRegularModels.spanIn R {g ^ d} := by
    rw [Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hW hR hR0 hd]
    show _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.integralClosureIdeal R0 (Desingularization.SemistableReduction.BallPresentations.powIdeal J d R0)) = _
    apply Set.Subset.antisymm
    · have hsub : _root_.Desingularization.LogRegularModels.integralClosureIdeal R0 (Desingularization.SemistableReduction.BallPresentations.powIdeal J d R0) ⊆ _root_.Desingularization.LogRegularModels.integralClosureIdeal R (_root_.Desingularization.LogRegularModels.spanIn R {g ^ d}) := by
        refine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).mono hd.1 fun x hx => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span ?_)
        rw [← hpd, hpd']
        exact Submodule.subset_span hx
      rw [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).span.2.1, (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).princ hN] at hsub
      exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 hsub)
    · rw [← hpd, hpd']
      exact SetLike.coe_subset_coe.2
        (Submodule.span_mono fun x hx => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span hx))
  show _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.pullback W (Desingularization.SemistableReduction.BallPresentations.powIdeal P s) R, ∃ b ∈ _root_.Desingularization.LogRegularModels.pullback W (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d)) R, f = a * b} = _
  rw [h1, h2, Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.spanIn_products_spanIn_singleton]

end BlowupOfModel
end Desingularization.WeakFactorization.SchemeModels

namespace Desingularization.WeakFactorization.SchemeModels
open AlgebraicGeometry CategoryTheory
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

namespace BlowupOfModel
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pullback_idealSheaf_eq {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) (I₀ : X₀.IdealSheafData) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hIJ : ∀ x, M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) = J (M₀.stalkSubalgebra x)) : _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) = _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks J := by
  funext R'
  unfold _root_.Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hd, hf⟩
    exact ⟨_, ⟨x, rfl⟩, hd, hIJ x ▸ hf⟩
  · rintro ⟨_, ⟨x, rfl⟩, hd, hf⟩
    exact ⟨_, ⟨x, rfl⟩, hd, (hIJ x).symm ▸ hf⟩

end BlowupOfModel

namespace BlowupOfModel

open Desingularization.SemistableReduction.RegularSncBlowups Desingularization.LogResolution.SingleBlowupResolution.IdealBoundCharts Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans in
theorem exists_blowup_principalizing (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
    {X₀ : Scheme.{u}} [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) (I₀ : X₀.IdealSheafData)
    (hallreg : ∀ x, IsRegularLocalRing (X₀.presheaf.stalk x)) (hgen : genericPoint X₀ ∉ I₀.support) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hspace : (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks = M₀.spaceOfStalks)
    (hVM : _root_.Desingularization.LogRegularModels.IsNormalVariety M₀.spaceOfStalks) (hJM : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M₀.spaceOfStalks J) (hIJ : ∀ x, M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) = J (M₀.stalkSubalgebra x)) :
    ∃ (a : X₀.IdealSheafData) (W : Scheme.{u}) (_ : IsIntegral W) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (π : W ⟶ X₀),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ (a.support : Set X₀) ⊆ I₀.support ∧ Desingularization.SemistableReduction.SchemeModels.IsCompatible M₀ M' π ∧
      (∀ w, M'.stalkSubalgebra w ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup M₀.spaceOfStalks J) ∧ (∀ w, _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) ∧ IsProper π ∧
      ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup M₀.spaceOfStalks J, ∃ f : K, f ≠ 0 ∧ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf a) R = _root_.Desingularization.LogRegularModels.spanIn R {f} := by
  have hCond : _root_.Desingularization.SemistableReduction.RegularSncBlowups.ConductorContainsPow k := _root_.Desingularization.SemistableReduction.RegularSncBlowups.conductorContainsPow k
  have hRed : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.BlowupChartLocalToGlobal k := _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.blowupChartLocalToGlobal k
  have hCore : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SpecBlowupChartMemNormalizedChart k := _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.specBlowupChartMemNormalizedChart k
  have hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k := _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powMulIntegralClosurePowEqSpan k
  have hIA : _root_.Desingularization.SemistableReduction.RegularSncBlowups.IdealOfIdealSheafEqSpanSections k := _root_.Desingularization.SemistableReduction.RegularSncBlowups.ideal_eq_span_affineSections k
  have hMap : _root_.Desingularization.SemistableReduction.RegularSncBlowups.PushforwardIdealEqSpan k := _root_.Desingularization.SemistableReduction.RegularSncBlowups.pushforwardIdealEqSpan_of_idealEqSpan k hIA
  have hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks := hspace ▸ hVM
  have hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J := hspace ▸ hJM
  have hpe := pullback_idealSheaf_eq M₀ I₀ J hIJ
  have hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support := fun x h => (h (hallreg x)).elim
  have hPr : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R' := by
    intro R' hR'
    rw [hspace] at hR'
    rw [hpe]
    exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hVM hJM).2.2.1 R' hR'
  have hone : ∀ R ∈ (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R := by
    intro R hR h1
    rw [hspace] at hR
    rwa [hpe, Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem hVM hJM hR] at h1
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
  have haJb : ∀ y, M₀.idealOfIdealSheaf a (M₀.stalkSubalgebra y) = Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.powMulIntegralClosurePowIdeal M₀ I₀ J s d (M₀.stalkSubalgebra y) := by
    intro y
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    have hic : IsIntegrallyClosed (M₀.stalkSubalgebra y) :=
      Desingularization.SemistableReduction.SchemeModels.isIntegrallyClosed_of_isRegular k K X₀ M₀ y ((Desingularization.SemistableReduction.SchemeModels.stalkRegularIntegrallyClosedIff k K X₀ M₀ y).1.mp (hallreg y))
    have hNor : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (M₀.stalkSubalgebra y) := Desingularization.SemistableReduction.SchemeModels.Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Desingularization.SemistableReduction.SchemeModels.Normalization.spansFractionField_stalkSubalgebra M₀ y) hic
    have hnorm : _root_.Desingularization.LogRegularModels.normalization (M₀.stalkSubalgebra y) = M₀.stalkSubalgebra y :=
      le_antisymm (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.normalization_le le_rfl hNor) (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _)
    have hloc := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k K X₀ M₀ y
    obtain ⟨x', hx'⟩ := Desingularization.SemistableReduction.SchemeModels.Normalization.exists_stalkSubalgebra_eq_of_mem_normalization M₀ hNF (M₀.stalkSubalgebra y)
      ⟨M₀.stalkSubalgebra y, ⟨y, rfl⟩, by rw [hnorm]; exact hloc, Desingularization.SemistableReduction.SchemeModels.Domination.dominates_refl _⟩
    have hfx : Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization X₀ x' = y := by
      have h := Desingularization.SemistableReduction.SchemeModels.Normalization.dominates_normalizationModel M₀ hNF x'
      rw [hx'] at h
      exact (Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k K X₀ M₀ (M₀.stalkSubalgebra y) y _ hloc (Desingularization.SemistableReduction.SchemeModels.Domination.dominates_refl _) h).symm
    have hE := Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.powMulIntegralClosurePowIdeal_stalk_eq_spanIn hBg hV ch.toGeneratorChart s d x' (hfx ▸ hyc)
    rw [hx'] at hE
    rw [Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.idealOfIdealSheaf_pushforward_eq_spanIn hBg hMap hV hJb ch.toGeneratorChart hs hyc, ← hE]
  have hVn : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup M₀.spaceOfStalks J) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hVM hJM).1
  refine ⟨a, Desingularization.Blowup.blowup a, hint, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0, Desingularization.Blowup.blowup.proj a,
    hf, fun y hy => hsupp y hy, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.compat_modelOfBirational M₀ _ U0 hU0, fun w => hspace ▸ hnbl w, Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.dominates_modelOfBirational M₀ _ U0 hU0, hprop,
    fun R hR => ?_⟩
  obtain ⟨A, hA, hRA, -⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_chart_of_mem hVn hR
  obtain ⟨hRl, hRN, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint ⟨A, hA, hRA⟩
  obtain ⟨g, hg⟩ := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hVM hJM).2.2.1 R hR
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := id hR
  obtain ⟨y, rfl⟩ := hR0
  have hP : _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R = _root_.Desingularization.LogRegularModels.spanIn R {g} := by
    rw [hpe, Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hVM hRl ⟨y, rfl⟩ hd, Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem hVM hJM ⟨y, rfl⟩, ← Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hVM hRl ⟨y, rfl⟩ hd,
      hg]
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_finite_generators_of_mem hVM hJM ⟨y, rfl⟩
    have hfm : f ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks J R := by
      rw [Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hVM hRl ⟨y, rfl⟩ hd, hS]
      exact Submodule.subset_span (Submodule.subset_span hfS)
    rw [hg] at hfm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hfm
    exact hf0 (by rw [← hc, smul_zero])
  refine ⟨g ^ s * g ^ d, mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ hg0), ?_⟩
  rw [Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hVM hRl ⟨y, rfl⟩ hd, haJb y]
  exact span_mul_pow_eq_of_principal hVM _ J hRl hRN ⟨y, rfl⟩ hd hP hg s d

end BlowupOfModel
end Desingularization.WeakFactorization.SchemeModels

namespace Desingularization.WeakFactorization.SchemeModels
open AlgebraicGeometry CategoryTheory
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

theorem scheme_of_model : SchemeOfModel.{u} := by
  intro k _ _ K _ _ Y _ M B J hreg hB hV hJ hOff _
  have := M.sep
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated M.s
  have hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k
  have hPL := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k
  have hic0 : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x) := fun x =>
    Desingularization.SemistableReduction.SchemeModels.isIntegrallyClosed_of_isRegular k K Y M x ((Desingularization.SemistableReduction.SchemeModels.stalkRegularIntegrallyClosedIff k K Y M x).1.mp (hreg x))
  have hspace : (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF).spaceOfStalks = M.spaceOfStalks := by
    ext R
    constructor
    · rintro ⟨x', rfl⟩
      exact ⟨_, (Desingularization.SemistableReduction.SchemeModels.Normalization.stalkSubalgebra_normalizationModel_eq_of_isIntegrallyClosed M hNF x' (hic0 _)).symm⟩
    · rintro ⟨x, rfl⟩
      have hn : _root_.Desingularization.LogRegularModels.normalization (M.stalkSubalgebra x) = M.stalkSubalgebra x := le_antisymm
        (fun z hz => Desingularization.SemistableReduction.SchemeModels.Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Desingularization.SemistableReduction.SchemeModels.Normalization.spansFractionField_stalkSubalgebra M _) (hic0 x) z
          (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 hz))
        (fun z hz => Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2
          (isIntegral_algebraMap (x := (⟨z, hz⟩ : M.stalkSubalgebra x))))
      have hmem : M.stalkSubalgebra x ∈ Desingularization.SemistableReduction.SchemeModels.normalization M.spaceOfStalks :=
        ⟨M.stalkSubalgebra x, ⟨x, rfl⟩, by rw [hn]; exact hPL K Y M x, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl _⟩
      obtain ⟨x', hx'⟩ := Desingularization.SemistableReduction.SchemeModels.Normalization.exists_stalkSubalgebra_eq_of_mem_normalization M hNF (M.stalkSubalgebra x) hmem
      exact ⟨x', hx'⟩
  set I₀ := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealSheafOfCoherentIdeal M hV hJ
  have hIJ : ∀ x, M.idealOfIdealSheaf I₀ (M.stalkSubalgebra x) = J (M.stalkSubalgebra x) := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealOfIdealSheaf_idealSheafOfCoherentIdeal M hV hJ
  have hsuppI : (I₀.support : Set Y) ⊆ B.support := by
    intro y hy
    by_contra hn
    have h1 : (1 : K) ∈ J (M.stalkSubalgebra y) := hOff _ ⟨y, rfl⟩ (Desingularization.SemistableReduction.SchemeModels.Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M hn)
    rw [← hIJ] at h1
    exact Desingularization.SemistableReduction.SchemeModels.notMemSupportOfOneMemIdeal k K Y M I₀ y h1 hy
  have hgen : genericPoint Y ∉ I₀.support := fun h => Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.genericPoint_not_mem_support hB (hsuppI h)
  obtain ⟨a, W, hW, M1, g, hbl, hsupp, hcomp, hnbl, hdom, hprop, hpr⟩ :=
    BlowupOfModel.exists_blowup_principalizing k M I₀ hreg hgen J hNF hspace hV hJ hIJ
  exact ⟨W, hW, M1, g, a, ⟨hbl, hsupp.trans hsuppI, hcomp, hdom, hnbl, hpr, hprop⟩⟩

end Desingularization.WeakFactorization.SchemeModels
