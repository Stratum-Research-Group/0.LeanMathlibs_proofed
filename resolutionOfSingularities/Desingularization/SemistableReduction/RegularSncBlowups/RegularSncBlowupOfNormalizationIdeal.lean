import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationGenerators
import Desingularization.LogResolution.NormalizedBlowupResolution.IntegralClosurePowerPullback
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.SchemeModels.LogResolutionOfModels
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.SchemeModels.OpennessOfRegularLocus
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

def ExistsRegularSncBlowupOfDimLE (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)), IsIntegral X → IsSeparated f →
    LocallyOfFiniteType f → QuasiCompact f → topologicalKrullDim X ≤ n →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ (a.support : Set X) ⊆ _root_.Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus X ∧
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)) ∧
      _root_.Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (π ⁻¹ᵁ U)

theorem existsRegularSncBlowup_of_existsNormalizationIdealRegularSnc (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hG : Desingularization.SemistableReduction.RegularSncBlowups.ExistsNormalizationIdealRegularSnc k n) (hCore : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SpecBlowupChartMemNormalizedChart k)
    (hCond : Desingularization.SemistableReduction.RegularSncBlowups.ConductorContainsPow k) (hRed : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.BlowupChartLocalToGlobal k) (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hMap : Desingularization.SemistableReduction.RegularSncBlowups.PushforwardIdealEqSpan k) (hIA : Desingularization.SemistableReduction.RegularSncBlowups.IdealOfIdealSheafEqSpanSections k) : Desingularization.SemistableReduction.RegularSncBlowups.ExistsRegularSncBlowupOfDimLE k n := by
  intro X f hX hsep hlft hqc hdim
  let φk : k →+* X.functionField := (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
  letI : Algebra k X.functionField := φk.toAlgebra
  let M₀ : FunctionFieldModel X k X.functionField := ⟨f, hlft, hqc, hsep, RingHom.id _, Function.bijective_id, fun c => rfl⟩
  haveI : QuasiSeparatedSpace X := by
    haveI := hsep
    exact quasiSeparatedSpace_of_quasiSeparated f
  have htr : Algebra.trdeg k X.functionField ≤ n :=
    DegreeZeroModels.trdeg_functionField_le_of_topologicalKrullDim_le f n hdim
  have hclosed : IsClosed {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)} :=
    (regularLocusIsOpen k (LogCharts.dimensionFormula k) X.functionField X M₀).isClosed_compl
  let I₀ : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨_, hclosed⟩
  have hI₀ : ∀ x : X, x ∈ I₀.support ↔ ¬ IsRegularLocalRing (X.presheaf.stalk x) := by
    intro x
    have : (I₀.support : Set X) = {x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)} := by
      exact congrArg SetLike.coe (TopologicalSpace.Closeds.ext rfl : I₀.support = ⟨_, hclosed⟩)
    exact Set.ext_iff.mp this x
  have hNF : NormalizationFinite k := normalizationFinite k
  obtain ⟨J, hV, hJ, hreg, hnc, hpr, hone⟩ := hG X.functionField X M₀ hNF I₀ htr (fun x => (hI₀ x).symm)
  obtain ⟨a, W, hW, M', π, U, hbl, hsupp, hcomp, hmem, hdom, hWreg, hprop, hUne, hiso, hU⟩ :=
    exists_regular_blowup_dominating_normalizedBlowup k hCore hCond hRed hBg hMap hIA M₀ hNF I₀ hI₀ J hV hJ hreg hpr hone
  refine ⟨a, W, π, U, hbl, hsupp, hW, hWreg, hprop, hUne, hiso, hU, ?_⟩
  have hSR : StalkSubalgebraMemSpecSelf k := isLocalRing_stalkSubalgebra k
  have hDD : DominationDeterminesPoint k := dominationDeterminesPoint k
  have hWnorm : _root_.Desingularization.LogRegularModels.IsNormalVariety M'.spaceOfStalks :=
    isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k (subalgebraSpectrumProperties k) _ W M'
      (fun w => (Normalization.isIntegrallyClosed_stalk_iff M' w).mp
        (by haveI := hWreg w; exact IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _))
  intro w
  haveI := StalkSpecialization.isLocalRing_stalkSubalgebra M' w
  have hpt : IsPoint (M'.stalkSubalgebra w) := by
    obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).1 hWnorm ⟨w, rfl⟩
    exact ⟨A, hA, hRA⟩
  obtain ⟨-, m, z, S, hz, hdimR, hrad⟩ :=
    (LogCharts.LogChartProperties.sncIffRegularParameters k X.functionField _ (M'.stalkSubalgebra w) hpt).mp
      (hnc _ (hmem w))
  let g : W.presheaf.stalk w →+* M'.stalkSubalgebra w :=
    (AffineCharts.stalkToField M' w).codRestrict (M'.stalkSubalgebra w)
      (fun b => (AffineCharts.mem_stalkSubalgebra M').mpr ⟨b, rfl⟩)
  have hgbij : Function.Bijective g := by
    refine ⟨fun b c hbc => SectionSubalgebras.stalkToField_injective M' w (congrArg Subtype.val hbc), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := (AffineCharts.mem_stalkSubalgebra M').mp hy
    exact ⟨b, rfl⟩
  let e : W.presheaf.stalk w ≃+* M'.stalkSubalgebra w := RingEquiv.ofBijective g hgbij
  refine ⟨hWreg w, m, fun i => e.symm (z i), S, ?_, ?_, ?_⟩
  · have hr : Set.range (fun i => e.symm (z i)) = e.symm '' Set.range z := Set.range_comp _ _
    rw [hr, ← Ideal.map_span, hz]
    exact IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e.symm)
  · rw [ringKrullDim_eq_of_ringEquiv e]
    exact hdimR
  · intro w' h
    have hπ : π w' ⤳ π w := h.map π.continuous
    have hgK : ((∏ i ∈ S, z i : M'.stalkSubalgebra w) : X.functionField) ∈ M'.stalkSubalgebra w := Subtype.property _
    have key := StalkSpecialization.one_mem_idealOfIdealSheaf_iff_isUnit_of_dominates M₀ hSR hDD I₀ hπ M' h
      (hdom w) (hdom w') hgK hrad
    have hval : AffineCharts.stalkToField M' w' ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, e.symm (z i))) =
        ((∏ i ∈ S, z i : M'.stalkSubalgebra w) : X.functionField) := by
      rw [StalkSpecialization.stalkToField_stalkSpecializes]
      have he : e (∏ i ∈ S, e.symm (z i)) = ∏ i ∈ S, z i := by simp [map_prod]
      exact congrArg Subtype.val he
    rw [StalkSpecialization.isUnit_iff_isUnit_stalkToField M' w', hval, ← key, Scheme.Hom.mem_preimage]
    constructor
    · intro hw
      exact Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M₀
        (fun hs => (hI₀ _).mp hs ((hU _).mp hw))
    · intro h1
      have hns := notMemSupportOfOneMemIdeal k X.functionField X M₀ I₀ (π w') h1
      exact (hU _).mpr (by_contra fun hnr => hns ((hI₀ _).mpr hnr))

end Desingularization.SemistableReduction.RegularSncBlowups
