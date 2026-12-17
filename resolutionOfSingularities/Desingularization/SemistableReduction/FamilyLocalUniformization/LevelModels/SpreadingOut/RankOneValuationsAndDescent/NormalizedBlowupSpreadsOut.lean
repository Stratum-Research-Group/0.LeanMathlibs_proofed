import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadNormalizedBlowup
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalReducedLevelForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapSubalgebraNormal
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_mem_normalizedBlowup_dominates {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J)
    {R0 W : Subalgebra g.vE.integer K} (hR0 : R0 ∈ X) (hW : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra W) (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W R0) :
    ∃ R1 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W R1 := by
  obtain ⟨A, hA, hRA, hAX⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g).pt hX hR0
  obtain ⟨T, hfin, hTA, ⟨f, hfT, hf0⟩, hgen⟩ := hJ A hA hAX
  obtain ⟨hWl, hWn, hpr⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).val hW
  obtain ⟨t, htT, hspan⟩ := hpr T hfin ⟨f, hfT⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    have : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span W {(0 : K)} := by
      rw [← hspan]
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.subset_span W T hfT
    obtain ⟨z, -, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_singleton_iff.1 this
    exact hf0 (by rw [e, mul_zero])
  have hle : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A T t ≤ W :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalizedBlowupChart_le (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRA).trans hd.1) hWn
      fun x hx => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.div_mem_of_span_eq_span_singleton ht0 hspan hx
  obtain ⟨R1, ⟨h1, h2⟩, -⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).centre hWl hle
  exact ⟨R1, ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_le_iff_of_isGeneratedOn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g) hX hAX ⟨hTA, hgen⟩).2 ⟨t, htT, ht0, h1⟩).1, h2⟩

theorem mem_span_formUniformizer_of_pow_mem (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {A R1 : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A)
    (hR1 : R1 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) {y : L.formField} {m : ℕ} (hy : y ∈ L.comapSubalgebra R1) (hm : 0 < m)
    (h : y ^ m ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R1) {L.formUniformizer}) : y ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R1) {L.formUniformizer} := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨p, hp, rfl⟩ := hR1
  have hq := L.isPrime_comap_comapSubalgebraHom (A := A) hp
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hp] at hy h ⊢
  have hloc := (hB.spec_iff.1 (⟨_, hq, rfl⟩ : Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra A) (p.comap (L.comapSubalgebraHom A)) ∈ Desingularization.LogRegularModels.spec (L.comapSubalgebra A))).2
  obtain ⟨b, hb, hbU, h1⟩ := (hB.span_loc hloc).1 h
  obtain ⟨a, ha, b0, hb0, hb0U, e⟩ := hloc.2 y hy
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hb00 : b0 ≠ 0 := hb0U.2.1
  have hw : (b * a) ^ (k + 1) ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra A) {L.formUniformizer} := by
    have : (b * a) ^ (k + 1) = (b ^ k * b0 ^ (k + 1)) * (b * y ^ (k + 1)) := by
      have ea : a = y * b0 := by rw [e]; field_simp
      rw [ea]; ring
    rw [this]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_spanIn (mul_mem (pow_mem hb _) (pow_mem hb0 _)) h1
  have h2 := (Desingularization.SemistableReduction.LevelSubrings.normalChart_hasNormalReducedLevelForm kk g K L A hch hA.2.2).2.2 (b * a) (k + 1) (mul_mem hb ha) hm hw
  refine (hB.span_loc hloc).2 ⟨b * b0, mul_mem hb hb0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_mul hbU hb0U, ?_⟩
  have : b * b0 * y = b * a := by rw [e]; field_simp
  rw [this]; exact h2

end

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}

theorem isRadicalUniformizerSpan_of_spaceIsOfLevel (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J) (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍)
    (hSL : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍 := by
  intro S' hS' y m hy hym hm
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have h𝒴 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isNormalVariety_normalizedBlowup h𝔍
  obtain ⟨B0, hB0, hSB, hBY⟩ := hV.pt h𝒴 hS'
  have hSn : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal S' := (hB.pt ⟨B0, hB0, hSB⟩).2.1
  have hπS : L.formUniformizer ∈ S' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.formUniformizer_mem_of_mem_normalizedBlowup hS'
  suffices hz : y / L.formUniformizer ∈ S' from
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_spanIn_singleton_iff.2 ⟨_, hz, by rw [div_mul_cancel₀ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_ne_zero L)]⟩
  refine hSn _ (hB.normal_val.2 fun O hO hSO => ?_)
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits O
  swap
  · have hU : Desingularization.LogRegularModels.IsUnitIn O L.formUniformizer := by
      by_contra h
      exact hv ⟨hSO hπS, h⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hSO hy) hU.2.2
  obtain ⟨hOl, -, -⟩ := hB.val hO
  obtain ⟨S1, ⟨hS1B, hOS1⟩, -⟩ := hB.centre hOl ((Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hSB).trans hSO)
  have hS1Y : S1 ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍 := hBY hS1B
  have hSS1 : S' ≤ S1 := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_isLocalizationOf_of_dominates (hB.spec_iff.1 hSB).2 (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hS1B) hSO hOS1
  obtain ⟨S0, hS0, j, hj, hj0, B1, hB1, hspec, hdom⟩ := id hS1Y
  have hOS0 : Desingularization.LogRegularModels.Dominates O S0 := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.dominates_trans hdom hOS1
  have hvS0 : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S0 := ⟨s.pin S0 hS0, fun hU => hv.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_mono hOS0.1 hU)⟩
  obtain ⟨R0, hR0, hR0V, rfl⟩ := s.vert S0 hS0 hvS0
  have hOst : L.subfieldIntegers ⊆ (O : Set L.formField) := fun x hx => hOS0.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L R0 hx)
  obtain ⟨W, hW, hdn, -, hWd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuationSubring_extending_formField kk g K L O hO hOst hv
  have hWR0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W R0 := by
    have := hWd _ hOS0
    rwa [← s.lev R0 hR0 hR0V] at this
  obtain ⟨R1, hR1, hWR1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_mem_normalizedBlowup_dominates hX hJ hR0 hW hWR0
  obtain ⟨S2, hS2, hR1S2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_mem_normalizedBlowup_dominated_of_mem hX h𝔍 hD hR1
  have hOR1 : Desingularization.LogRegularModels.Dominates O (L.comapSubalgebra R1) := by rw [← hdn]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.dominates_comapSubalgebra L hWR1
  have e12 : S1 = S2 := hV.dom_eq h𝒴 hS1Y hS2 hOl hOS1 (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.dominates_trans hR1S2 hOR1)
  have hle : S' ≤ L.comapSubalgebra R1 := hSS1.trans (by rw [e12]; exact hR1S2.1)
  obtain ⟨𝒜, -, h𝒜, hcov⟩ := hSL
  rw [hcov] at hR1
  obtain ⟨A, hA, hR1A⟩ := Set.mem_iUnion₂.1 hR1
  have h3 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_span_formUniformizer_of_pow_mem L (h𝒜 A hA).1 (h𝒜 A hA).2 hR1A (hle hy) hm (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spanIn_mono hle hym)
  obtain ⟨z, hz, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_spanIn_singleton_iff.1 h3
  rw [e, mul_div_cancel_right₀ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_ne_zero L)]
  exact hOR1.1 hz

end

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupSpreadsOutOfSpaceIsOfLevel : Desingularization.SemistableReduction.LevelSubrings.NormalizedBlowupSpreadsOutOfSpaceIsOfLevel.{u} := by
  intro kk _ _ g K _ _ L X s J 𝔍 hX hJ h𝔍 hD hSL
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.spreadNormalizedBlowup hX h𝔍 hD (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isRadicalUniformizerSpan_of_spaceIsOfLevel hX hJ h𝔍 hD hSL), rfl⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts
