import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.DiscreteSubfieldAxioms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationSpecLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupMembership
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K}

structure BlowupChartData (s : FormModel L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) where
  A : Subalgebra g.vE.integer K
  hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A
  hL : IsChartDefinedOverForm L A
  hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X
  hA' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A)
  hX' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) ⊆ s.𝒳
  T : Set L.FormField
  fin : T.Finite
  sub : T ⊆ L.restrictSubalgebra A
  gen' : ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A), 𝔍 S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T
  gen : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' T)

variable {s : FormModel L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

theorem exists_blowupChartData_chart_eq (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) {A : Subalgebra g.vE.integer K}
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hL : IsChartDefinedOverForm L A) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X) : ∃ d : BlowupChartData s J 𝔍, d.A = A := by
  obtain ⟨hA', hX'⟩ := s.chart A hA hX hL
  obtain ⟨T, hfin, hsub, -, hgen⟩ := h𝔍 _ hA' hX'
  refine ⟨⟨A, hA, hL, hX, hA', hX', T, hfin, hsub, hgen, ?_⟩, rfl⟩
  rintro R ⟨p, hp, rfl⟩
  have h1 := hD.1 _ (hX ⟨p, hp, rfl⟩)
  have hS : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) := restrictSubalgebra_localizationAt_mem_spec hL hp
  calc J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = L.extendIdeal _ (L.restrictSet (J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))) := h1.1
    _ = L.extendIdeal _ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) T) := by rw [← h1.2, hgen _ hS]
    _ = _ := LevelIdeal.extendIdeal_span L _ T

theorem exists_blowupChartData_mem_spec (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    ∃ d : BlowupChartData s J 𝔍, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec d.A := by
  obtain ⟨𝒜, -, h𝒜, hcov⟩ := s.cov
  have hR' := hR
  rw [hcov] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := by
    rw [hcov]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  obtain ⟨d, rfl⟩ := exists_blowupChartData_chart_eq h𝔍 hD (h𝒜 A hA).1 (h𝒜 A hA).2 hsub
  exact ⟨d, hRA⟩

namespace BlowupChartData
variable (d : BlowupChartData s J 𝔍) (t : L.FormField)

noncomputable def levelBlowupChart : Subalgebra L.valuation.integer L.FormField := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart (L.restrictSubalgebra d.A) d.T t

noncomputable def baseChangeBlowupChart : Subalgebra g.vE.integer K := L.baseChangeSubalgebra (d.levelBlowupChart t)

noncomputable def blowupChart : Subalgebra g.vE.integer K := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart d.A (L.incl '' d.T) (L.incl t)

theorem restrictSubalgebra_chart_le_levelBlowupChart : L.restrictSubalgebra d.A ≤ d.levelBlowupChart t := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_normalizedBlowupChart _ _ _

theorem isGeneratedOn_image_generators : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn d.A J (L.incl '' d.T) :=
  ⟨by rintro _ ⟨f, hf, rfl⟩; exact d.sub hf, d.gen⟩

theorem isGeneratedOn_restrictSubalgebra_generators : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn (L.restrictSubalgebra d.A) 𝔍 d.T := ⟨d.sub, d.gen'⟩

theorem chart_le_baseChangeBlowupChart : d.A ≤ d.baseChangeBlowupChart t :=
  d.hL.le.trans (baseChangeSubalgebra_mono L (d.restrictSubalgebra_chart_le_levelBlowupChart t))

theorem div_mem_baseChangeBlowupChart {f : L.FormField} (hf : f ∈ d.T) : L.incl f / L.incl t ∈ d.baseChangeBlowupChart t := by
  rw [← map_div₀]
  exact inclusion_mem_baseChangeSubalgebra L (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.div_mem_normalizedBlowupChart _ _ hf)

theorem baseChangeBlowupChart_le_blowupChart : d.baseChangeBlowupChart t ≤ d.blowupChart t := by
  refine baseChangeSubalgebra_le L fun b hb => ?_
  have h1 : IsIntegral (Algebra.adjoin L.valuation.integer ((L.restrictSubalgebra d.A : Set L.FormField) ∪ (fun f => f / t) '' d.T)) b :=
    isIntegral_of_mem_adjoin_isIntegral _ hb
  refine Algebra.subset_adjoin (isIntegral_inclusion_of_forall_mem L (R := Algebra.adjoin g.vE.integer
    ((d.A : Set K) ∪ (fun f => f / L.incl t) '' (L.incl '' d.T))) ?_ h1)
  intro e he
  have : Algebra.adjoin L.valuation.integer ((L.restrictSubalgebra d.A : Set L.FormField) ∪ (fun f => f / t) '' d.T) ≤ L.restrictSubalgebra (Algebra.adjoin g.vE.integer
      ((d.A : Set K) ∪ (fun f => f / L.incl t) '' (L.incl '' d.T))) := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨f, hf, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hy)
    · show L.incl (f / t) ∈ Algebra.adjoin g.vE.integer
        ((d.A : Set K) ∪ (fun f => f / L.incl t) '' (L.incl '' d.T))
      rw [map_div₀]
      exact Algebra.subset_adjoin (Or.inr ⟨L.incl f, ⟨f, hf, rfl⟩, rfl⟩)
  exact this he

theorem blowupChart_le_baseChangeBlowupChart_of_isNormal (hn : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal (d.baseChangeBlowupChart t)) : d.blowupChart t ≤ d.baseChangeBlowupChart t :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalizedBlowupChart_le (specLocalization_rankOneBase g) (d.chart_le_baseChangeBlowupChart t) hn (by rintro _ ⟨f, hf, rfl⟩; exact d.div_mem_baseChangeBlowupChart t hf)

theorem isChartDefinedOverForm_baseChangeBlowupChart : IsChartDefinedOverForm L (d.baseChangeBlowupChart t) := isChartDefinedOverForm_baseChangeSubalgebra L (d.levelBlowupChart t)

theorem restrictSubalgebra_baseChangeBlowupChart : L.restrictSubalgebra (d.baseChangeBlowupChart t) = d.levelBlowupChart t := restrictSubalgebra_baseChangeSubalgebra L (d.levelBlowupChart t)

theorem mem_normalizedBlowup_and_restrict_le_iff {S' : Subalgebra L.valuation.integer L.FormField} :
    (S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍 ∧ L.restrictSubalgebra d.A ≤ S') ↔ ∃ t ∈ d.T, t ≠ 0 ∧ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.levelBlowupChart t) :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_le_iff_of_isGeneratedOn (specLocalization_discreteSubfield L) (varietyProperties_discreteSubfield L) s.var d.hX' d.isGeneratedOn_restrictSubalgebra_generators

theorem mem_normalizedBlowup_and_chart_le_iff (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) {R' : Subalgebra g.vE.integer K} :
    (R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J ∧ d.A ≤ R') ↔ ∃ t ∈ d.T, t ≠ 0 ∧ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.blowupChart t) := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_le_iff_of_isGeneratedOn (specLocalization_rankOneBase g) (varietyProperties_rankOneBase g) hX d.hX d.isGeneratedOn_image_generators]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h0, h⟩
    exact ⟨t, ht, fun e => h0 (by rw [e, map_zero]), h⟩
  · rintro ⟨t, ht, h0, h⟩
    exact ⟨_, ⟨t, ht, rfl⟩, (map_ne_zero L.incl).2 h0, h⟩

end BlowupChartData
end
end Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts
