import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalizedBlowupCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalChartForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelPoints
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationRingExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationSpecLocalization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocallyGeneratedIdeal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem uniformizerForm_mem (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ S :=
  S.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

theorem exists_mem_normalizedBlowup_dominates {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J)
    {R0 W : Subalgebra g.vE.integer K} (hR0 : R0 ∈ X) (hW : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra W) (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W R0) :
    ∃ R1 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W R1 := by
  obtain ⟨A, hA, hRA, hAX⟩ := (varietyProperties_rankOneBase g).pt hX hR0
  obtain ⟨T, hfin, hTA, ⟨f, hfT, hf0⟩, hgen⟩ := hJ A hA hAX
  obtain ⟨hWl, hWn, hpr⟩ := (specLocalization_rankOneBase g).val hW
  obtain ⟨t, htT, hspan⟩ := hpr T hfin ⟨f, hfT⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    have hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span W {(0 : K)} := by
      rw [← hspan]
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.subset_span W T hfT
    obtain ⟨z, -, e⟩ := mem_span_singleton_iff.1 hf
    exact hf0 (by rw [e, mul_zero])
  have hle : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A T t ≤ W :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalizedBlowupChart_le (specLocalization_rankOneBase g) ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRA).trans hd.1) hWn
      fun x hx => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.div_mem_of_span_eq_span_singleton ht0 hspan hx
  obtain ⟨R1, ⟨h1, h2⟩, -⟩ := (specLocalization_rankOneBase g).centre hWl hle
  exact ⟨R1, ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.mem_normalizedBlowup_le_iff_of_isGeneratedOn (specLocalization_rankOneBase g) (varietyProperties_rankOneBase g) hX hAX ⟨hTA, hgen⟩).2 ⟨t, htT, ht0, h1⟩).1, h2⟩

theorem mem_span_uniformizerForm_of_pow_mem (L : FunctionFieldForm g K) {A R1 : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hch : IsChartDefinedOverForm L A)
    (hR1 : R1 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) {y : L.FormField} {m : ℕ} (hy : y ∈ L.restrictSubalgebra R1) (hm : 0 < m)
    (h : y ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R1) {L.uniformizerForm}) : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R1) {L.uniformizerForm} := by
  have hB := specLocalization_discreteSubfield L
  obtain ⟨p, hp, rfl⟩ := hR1
  have hq := L.isPrime_comap_restrictSubalgebraHom (A := A) hp
  rw [restrictSubalgebra_localizationAt hch hp] at hy h ⊢
  have hloc := (hB.spec_iff.1
    (⟨_, hq, rfl⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A))).2
  obtain ⟨b, hb, hbU, h1⟩ := (hB.span_loc hloc).1 h
  obtain ⟨a, ha, b0, hb0, hb0U, e⟩ := hloc.2 y hy
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hb00 : b0 ≠ 0 := hb0U.2.1
  have hw : (b * a) ^ (k + 1) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) {L.uniformizerForm} := by
    have hexp : (b * a) ^ (k + 1) = (b ^ k * b0 ^ (k + 1)) * (b * y ^ (k + 1)) := by
      have ea : a = y * b0 := by rw [e]; field_simp
      rw [ea]; ring
    rw [hexp]
    exact LevelIdeal.mul_mem_span (mul_mem (pow_mem hb _) (pow_mem hb0 _)) h1
  have h2 := (normalChartFormNormalAndReduced kk g K L A hch hA.2.2).2.2 (b * a) (k + 1) (mul_mem hb ha) hm hw
  refine (hB.span_loc hloc).2 ⟨b * b0, mul_mem hb hb0, LevelIdeal.isUnitIn_mul hbU hb0U, ?_⟩
  have hbb : b * b0 * y = b * a := by rw [e]; field_simp
  rw [hbb]
  exact h2

end

end Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts
