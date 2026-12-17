import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithUnitDenominator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupMembership
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupPrincipalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartDefinedOverAdjoin
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.UnitDenominatorFractions
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapSubalgebraNormal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationPoint
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K}

structure BlowupChartData (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField) where
  A : Subalgebra g.vE.integer K
  hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A
  hL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A
  hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X
  A' : Subalgebra kk L.formField
  hA' : Desingularization.LogRegularModels.IsAffineChart A'
  hX' : Desingularization.LogRegularModels.spec A' ⊆ s.𝒳
  mod : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) A'
  T : Set L.formField
  fin : T.Finite
  sub : T ⊆ A'
  gen' : ∀ S ∈ Desingularization.LogRegularModels.spec A', 𝔍 S = Desingularization.LogRegularModels.spanIn S T
  gen : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' T)

variable {s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}

theorem exists_blowupChartData_chart_eq (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : _root_.Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) {A : Subalgebra g.vE.integer K}
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X) : ∃ d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.BlowupChartData s J 𝔍, d.A = A := by
  obtain ⟨A', hA', hX', hmod⟩ := s.chart A hA hX hL
  obtain ⟨T, hfin, hsub, -, hgen⟩ := h𝔍 A' hA' hX'
  refine ⟨⟨A, hA, hL, hX, A', hA', hX', hmod, T, hfin, hsub, hgen, ?_⟩, rfl⟩
  rintro R ⟨p, hp, rfl⟩
  have h1 := hD.1 _ (hX ⟨p, hp, rfl⟩)
  have hS : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∈ Desingularization.LogRegularModels.spec A' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.comapSubalgebra_localizationAt_mem_spec hL hmod hp
  calc J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = L.spanImage _ (L.comapSet (J (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))) := h1.1
    _ = L.spanImage _ (Desingularization.LogRegularModels.spanIn (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) T) := by rw [← h1.2, hgen _ hS]
    _ = _ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanImage_spanIn L _ T

theorem exists_blowupChartData_mem_spec (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : _root_.Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    ∃ d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.BlowupChartData s J 𝔍, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec d.A := by
  obtain ⟨𝒜, -, h𝒜, hcov⟩ := s.cov
  have hR' := hR
  rw [hcov] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := by
    rw [hcov]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  obtain ⟨d, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_blowupChartData_chart_eq h𝔍 hD (h𝒜 A hA).1 (h𝒜 A hA).2 hsub
  exact ⟨d, hRA⟩

namespace BlowupChartData
variable (d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.BlowupChartData s J 𝔍) (t : L.formField)

def modelBlowupChart : Subalgebra kk L.formField := Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart d.A' d.T t

noncomputable def baseChangeModelBlowupChart : Subalgebra g.vE.integer K := L.baseChangeSubalgebra (d.modelBlowupChart t)

noncomputable def blowupChart : Subalgebra g.vE.integer K := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart d.A (L.incl '' d.T) (L.incl t)

theorem modelChart_le_modelBlowupChart : d.A' ≤ d.modelBlowupChart t := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalizedBlowupChart _ _ _

theorem modelChart_le_comapSubalgebra_chart : d.A' ≤ L.comapSubalgebra d.A := d.mod.le

theorem isFractionWithUnitDenominator_modelBlowupChart : ∀ y ∈ L.subfieldIntegers, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L (d.modelBlowupChart t) y := fun y hy =>
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator.mono (d.modelChart_le_modelBlowupChart t) ((d.mod y).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L d.A hy))

theorem isGeneratedOn_chart : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn d.A J (L.incl '' d.T) :=
  ⟨by rintro _ ⟨f, hf, rfl⟩; exact d.modelChart_le_comapSubalgebra_chart (d.sub hf), d.gen⟩

theorem isGeneratedOn_modelChart : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn d.A' 𝔍 d.T := ⟨d.sub, d.gen'⟩

theorem chart_le_baseChangeModelBlowupChart : d.A ≤ d.baseChangeModelBlowupChart t := by
  refine d.hL.le.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le L fun b hb => ?_)
  obtain ⟨a, ha, u, _, _, hui, rfl⟩ := (d.mod b).1 hb
  rw [div_eq_mul_inv, map_mul]
  exact mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L (d.modelChart_le_modelBlowupChart t ha)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_of_mem_subfieldIntegers L hui)

theorem div_mem_baseChangeModelBlowupChart {f : L.formField} (hf : f ∈ d.T) : L.incl f / L.incl t ∈ d.baseChangeModelBlowupChart t := by
  rw [← map_div₀]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.div_mem_normalizedBlowupChart _ _ hf)

theorem baseChangeModelBlowupChart_le_blowupChart : d.baseChangeModelBlowupChart t ≤ d.blowupChart t := by
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le L fun b hb => ?_
  have h1 : IsIntegral (Algebra.adjoin kk ((d.A' : Set L.formField) ∪ (fun f => f / t) '' d.T)) b := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_of_mem_adjoin_integral _ hb
  refine Algebra.subset_adjoin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_embedding_of_forall_embedding_mem L (R := Algebra.adjoin g.vE.integer
    ((d.A : Set K) ∪ (fun f => f / L.incl t) '' (L.incl '' d.T))) ?_ h1)
  intro e he
  have : Algebra.adjoin kk ((d.A' : Set L.formField) ∪ (fun f => f / t) '' d.T) ≤ L.comapSubalgebra (Algebra.adjoin g.vE.integer
      ((d.A : Set K) ∪ (fun f => f / L.incl t) '' (L.incl '' d.T))) := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨f, hf, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (d.modelChart_le_comapSubalgebra_chart hy))
    · show L.incl (f / t) ∈ Algebra.adjoin g.vE.integer
        ((d.A : Set K) ∪ (fun f => f / L.incl t) '' (L.incl '' d.T))
      rw [map_div₀]
      exact Algebra.subset_adjoin (Or.inr ⟨L.incl f, ⟨f, hf, rfl⟩, rfl⟩)
  exact this he

theorem blowupChart_le_of_isNormal (hn : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal (d.baseChangeModelBlowupChart t)) : d.blowupChart t ≤ d.baseChangeModelBlowupChart t :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalizedBlowupChart_le (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (d.chart_le_baseChangeModelBlowupChart t) hn (by rintro _ ⟨f, hf, rfl⟩; exact d.div_mem_baseChangeModelBlowupChart t hf)

end BlowupChartData
end

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
namespace BlowupChartData
variable (d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.BlowupChartData s J 𝔍) (t : L.formField)

theorem isAffineChart_modelBlowupChart : Desingularization.LogRegularModels.IsAffineChart (d.modelBlowupChart t) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).blc_chart d.hA' d.fin).1

theorem baseChangeModelBlowupChart_fg_isChartDefinedOver : (d.baseChangeModelBlowupChart t).FG ∧ Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L (d.baseChangeModelBlowupChart t) ∧ Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra (d.baseChangeModelBlowupChart t)) (d.modelBlowupChart t) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_fg_isChartDefinedOver_of_fg (d.isAffineChart_modelBlowupChart t).1 (d.isFractionWithUnitDenominator_modelBlowupChart t)

theorem mem_normalizedBlowup_and_modelChart_le_iff {S' : Subalgebra kk L.formField} :
    (S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍 ∧ d.A' ≤ S') ↔ ∃ t ∈ d.T, t ≠ 0 ∧ S' ∈ Desingularization.LogRegularModels.spec (d.modelBlowupChart t) :=
  (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).charts s.var d.hX' d.isGeneratedOn_modelChart

theorem mem_normalizedBlowup_and_chart_le_iff (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) {R' : Subalgebra g.vE.integer K} :
    (R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J ∧ d.A ≤ R') ↔ ∃ t ∈ d.T, t ≠ 0 ∧ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.blowupChart t) := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_le_iff_of_isGeneratedOn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g) hX d.hX d.isGeneratedOn_chart]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h0, h⟩
    exact ⟨t, ht, fun e => h0 (by rw [e, map_zero]), h⟩
  · rintro ⟨t, ht, h0, h⟩
    exact ⟨_, ⟨t, ht, rfl⟩, (map_ne_zero L.incl).2 h0, h⟩

end BlowupChartData
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts
