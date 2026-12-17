import Desingularization.SemistableReduction.GoodModels.BaseModelOfPullback
import Desingularization.SemistableReduction.GoodModels.ChartSectionsCorrespondence
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.BaseChangeSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.ChartSpecDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FormMonotone
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LyingOver
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.LocalRingSpace
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.Normalization.StalkSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.PropertiesAtAllLevels

open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isLocalRing_of_mem_of_isVariety {X : ModelSpace g.vE K} (hX : IsSeparatedVariety X) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hXs⟩, -⟩ := hX
  rw [hXs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, -, hRA⟩ := hR
  exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRA).1

theorem mem_spec_ascend (L : FunctionFieldForm g K) {X : ModelSpace g.vE K} (hX : IsSeparatedVariety X) {A' : Subalgebra L.valuation.integer L.FormField}
    (hup : spec (L.baseChangeSubalgebra A') ⊆ X) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) (hdn : L.restrictSubalgebra R ∈ spec A') :
    R ∈ spec (L.baseChangeSubalgebra A') := by
  have hRloc := isLocalRing_of_mem_of_isVariety hX hR
  have hle : L.baseChangeSubalgebra A' ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hdn ha
  obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hRloc hle
  have hR0X := hup hR0
  have : IsLocalRing R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 hRloc
  obtain ⟨V, hVval, hVdom⟩ := Desingularization.SemistableReduction.BlowupModels.Domination.exists_valuation_dominates R
  have := hX.2 R hR R0 hR0X V hVval hVdom (Desingularization.SemistableReduction.BlowupModels.Domination.dominates_trans hVdom hdom)
  rw [this]; exact hR0

theorem spreadModel_eq (L : FunctionFieldForm g K) {X : ModelSpace g.vE K} (s : FormModel L X) : s.𝒳 = L.formSpace X := by
  ext S
  constructor
  · intro hS
    obtain ⟨R, hR, rfl⟩ := s.loc S hS
    exact ⟨R, hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact s.sub R hR

end

theorem isIntegrallyClosed_of_mem_of_isVariety {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    {W : ModelSpace vk K} (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : IsIntegrallyClosed R := by
  have hR' := hR
  obtain ⟨⟨s, -, -, hch, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨p, hp, rfl⟩ := hRA
  have hN : ∀ z : K, IsIntegral (localizationAt A p) z → z ∈ localizationAt A p := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_localizationAt_of_isIntegral hp (hch A hA).2.2
  have hfr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra (localizationAt A p) := fun z => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hch A hA).2.1 z
    exact ⟨a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec ⟨p, hp, rfl⟩ ha, b, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec ⟨p, hp, rfl⟩ hb, hb0, rfl⟩
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isIntegrallyClosed_of_isNormal (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hfr) hN

theorem space_pullback : PullbackModelSpaceEqFormModel.{u} := by
  intro kk _ _ g K _ _ L L' X s s' hX hLL O _ _ _ κ X₀ _ f MF hsp hfn hlft Z _ p _ M' hA
  have hkG := SectionsAndPoints.exists_globalSection_map_eq_algebraMap MF.toValuedFunctionFieldModel f κ hfn
  have hbO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints g.Eb (isCoherentAtChartsAndPoints_valuation g)
  have hbL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints L.E (commutativeAlgebraAtLevels.coh kk g g.E₀ L.toDiscreteSubfieldOver)
  have hsn := spreadModel_eq L s
  have hsn' := spreadModel_eq L' s'
  have hvar : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety MF.stalkSpace := hsp ▸ s.var
  have hnorX : ∀ x : X₀, IsIntegrallyClosed (X₀.presheaf.stalk x) := fun x =>
    (Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.isIntegrallyClosed_stalk_iff_stalkSubalgebra MF.toValuedFunctionFieldModel x).2 (isIntegrallyClosed_of_mem_of_isVariety hvar ⟨x, rfl⟩)
  have hSD := chartSpecDescends_of_adjoin_of_localization FormsOverSubfield.adjoinHasFormOverSubfield FormsOverSubfield.formOfLocalizationEqOverSubfield FormsOverSubfield.existsPrimeLyingOverOverSubfield
  have hchart : ∀ (U : X₀.Opens) (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U),
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.baseChangeSubalgebra (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη)) ∧ IsChartDefinedOverForm L' (L.baseChangeSubalgebra (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη)) ∧
        spec (L.baseChangeSubalgebra (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη)) ⊆ X ∧ ∀ x ∈ U, MF.stalkSubalgebra x ∈ spec (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη) := by
    intro U hU hη
    have hAeq : Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη = SectionsAndPoints.A MF.toValuedFunctionFieldModel hkG U hη := rfl
    have hft : (((Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ f.appLE ⊤ U le_top).hom).FiniteType := by
      have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
        HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f hlft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
      rw [CommRingCat.hom_comp]
      exact h1.comp (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of O)).commRingCatIsoToRingEquiv.symm.surjective)
    have hAc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη) := by
      rw [hAeq]
      exact SectionsAndPoints.isAffineChart_sectionSubalgebra MF.toValuedFunctionFieldModel hkG hU hη κ _ (SectionsAndPoints.sectionMap_appLE MF.toValuedFunctionFieldModel f κ hfn U hη) hft
        (fun x _ => hnorX x)
    have hsub : spec (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη) ⊆ L.formSpace X := by
      intro R hR
      rw [hAeq] at hR
      obtain ⟨x, -, rfl⟩ := SectionsAndPoints.exists_point_eq_of_mem_spec MF.toValuedFunctionFieldModel hkG hU hη hR
      rw [← hsn, ← hsp]; exact ⟨x, rfl⟩
    obtain ⟨h1, h2, -, h4⟩ := isAffineChart_baseChangeSubalgebra_of_spec_subset FormsOverSubfield.adjoinHasFormOverSubfield FormsOverSubfield.formOfLocalizationEqOverSubfield L hbO hbL s.cov hAc hsub
    refine ⟨h1, (FormsOverSubfield.hasFormMonotoneOverSubfield kk g g.E₀ K L L' hLL).1 _ h2, h4, fun x hx => ?_⟩
    rw [hAeq]; exact SectionsAndPoints.point_mem_spec MF.toValuedFunctionFieldModel hkG hU hx
  ext R'
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
      X₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p z)) isOpen_univ
    have hη := SectionsAndPoints.genericPoint_mem hzU
    obtain ⟨hη', hAU⟩ := hA U hU hη
    have hU' : IsAffineOpen (p ⁻¹ᵁ U) := hU.preimage p
    have hpt : M'.stalkSubalgebra z ∈ spec (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage M' (p ⁻¹ᵁ U) hη') := Desingularization.SemistableReduction.BlowupModels.SectionsImage.stalkSubalgebra_mem_spec M' hU' hzU
    rw [hAU] at hpt
    obtain ⟨hc1, hc2, hc3, -⟩ := hchart U hU hη
    rw [← (hSD kk g g.E₀ K L' _ hc1 hc2).2] at hpt
    obtain ⟨R, hR, hRe⟩ := hpt
    rw [hsn', ← hRe]; exact ⟨R, hc3 hR, rfl⟩
  · intro hR'
    rw [hsn'] at hR'
    obtain ⟨R, hRX, rfl⟩ := hR'
    have hRL : L.restrictSubalgebra R ∈ MF.stalkSpace := by rw [hsp, hsn]; exact ⟨R, hRX, rfl⟩
    obtain ⟨x, hx⟩ := hRL
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hη := SectionsAndPoints.genericPoint_mem hxU
    obtain ⟨hc1, hc2, hc3, hc5⟩ := hchart U hU hη
    have hdn : L.restrictSubalgebra R ∈ spec (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη) := hx ▸ hc5 x hxU
    have hRu : R ∈ spec (L.baseChangeSubalgebra (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage MF U hη)) := mem_spec_ascend L hX hc3 hRX hdn
    obtain ⟨hη', hAU⟩ := hA U hU hη
    have hmem : L'.restrictSubalgebra R ∈ spec (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage M' (p ⁻¹ᵁ U) hη') := by
      rw [hAU, ← (hSD kk g g.E₀ K L' _ hc1 hc2).2]; exact ⟨R, hRu, rfl⟩
    obtain ⟨z, -, hz⟩ := Desingularization.SemistableReduction.BlowupModels.SectionsImage.exists_stalkSubalgebra_eq_of_mem_spec M' (hU.preimage p) hη' hmem
    exact ⟨z, hz⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

