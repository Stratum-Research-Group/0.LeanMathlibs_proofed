import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.RestrictSubalgebraSpan
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_baseChangeSubalgebra_inclusion_of_mem (M : FunctionFieldFormOver g B K) {A' : Subalgebra M.valuation.integer M.FormField} {x : M.FormField} (hx : x ∈ A') :
    M.incl x ∈ M.baseChangeSubalgebra A' := Algebra.subset_adjoin ⟨x, hx, rfl⟩

theorem baseChangeSubalgebra_le_of_le_restrictSubalgebra (M : FunctionFieldFormOver g B K) {A' : Subalgebra M.valuation.integer M.FormField} {R : Subalgebra g.vE.integer K}
    (h : A' ≤ M.restrictSubalgebra R) : M.baseChangeSubalgebra A' ≤ R := Algebra.adjoin_le (by rintro _ ⟨x, hx, rfl⟩; exact h hx)

theorem baseChangeSubalgebra_adjoin (M : FunctionFieldFormOver g B K) (s : Set M.FormField) :
    M.baseChangeSubalgebra (Algebra.adjoin M.valuation.integer s) = Algebra.adjoin g.vE.integer (M.incl '' s) := by
  apply le_antisymm
  · apply baseChangeSubalgebra_le_of_le_restrictSubalgebra
    intro x hx
    show M.incl x ∈ Algebra.adjoin g.vE.integer (M.incl '' s)
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap c =>
      have h : M.incl (algebraMap M.valuation.integer M.FormField c) = algebraMap g.Eb K ((c : M.E) : g.Eb) := M.compat (c : M.E)
      rw [h]
      exact Subalgebra.algebraMap_mem _ (⟨((c : M.E) : g.Eb), c.2⟩ : g.vE.integer)
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
  · exact Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)

theorem isChartDefinedOverForm_baseChangeSubalgebra_of_fg (h1 : AdjoinHasFormOverSubfield.{u}) (M : FunctionFieldFormOver g B K) {A' : Subalgebra M.valuation.integer M.FormField} (hfg : A'.FG) :
    IsChartDefinedOverForm M (M.baseChangeSubalgebra A') ∧ M.restrictSubalgebra (M.baseChangeSubalgebra A') = A' ∧ (M.baseChangeSubalgebra A').FG := by
  classical
  obtain ⟨s, rfl⟩ := hfg
  rw [baseChangeSubalgebra_adjoin]
  exact ⟨(h1 kk g B K M s).1, (h1 kk g B K M s).2, ⟨s.image M.incl, by rw [Finset.coe_image]⟩⟩

theorem dominates_restrictSubalgebra (M : FunctionFieldFormOver g B K) {R' R : Subalgebra g.vE.integer K} (h : Dominates R' R) :
    Dominates (M.restrictSubalgebra R') (M.restrictSubalgebra R) :=
  ⟨fun _ hx => h.1 hx, fun _ hx =>
    ⟨h.1 hx.1, fun hu => (h.2 ⟨hx.1, fun hv => hx.2 ((isUnitIn_restrictSubalgebra_formField_iff_isUnitIn M).2 hv)⟩).2 ((isUnitIn_restrictSubalgebra_formField_iff_isUnitIn M).1 hu)⟩⟩

theorem spec_restrictSubalgebra_eq_image (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u}) (M : FunctionFieldFormOver g B K) {A : Subalgebra g.vE.integer K}
    (hA : IsChartDefinedOverForm M A) : spec (M.restrictSubalgebra A) = M.restrictSubalgebra '' spec A := by
  ext S
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := h5 kk g B K M A hA q hq
    exact ⟨localizationAt A p, ⟨p, hp, rfl⟩, h4 kk g B K M A p hp hA⟩
  · rintro ⟨R, hR, rfl⟩
    exact restrictSubalgebra_mem_spec h4 M hA hR

theorem exists_eq_div_baseChangeSubalgebra (M : FunctionFieldFormOver g B K) {A' : Subalgebra M.valuation.integer M.FormField}
    (hF : ∀ x : M.FormField, ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧ x = a / b) :
    ∀ x : K, ∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ x = a / b := by
  have hadd : ∀ x y : K, (∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ x = a / b) →
      (∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ y = a / b) → ∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ x + y = a / b := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * b' + b * a', add_mem (mul_mem ha hb') (mul_mem hb ha'), b * b', mul_mem hb hb', mul_ne_zero hb0 hb0',
      div_add_div _ _ hb0 hb0'⟩
  have hmul : ∀ x y : K, (∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ x = a / b) →
      (∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ y = a / b) → ∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ x * y = a / b := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', mul_ne_zero hb0 hb0', div_mul_div_comm _ _ _ _⟩
  have hconst : ∀ c : g.Eb, ∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ algebraMap g.Eb K c = a / b := by
    intro c
    by_cases hc : g.vE c ≤ 1
    · exact ⟨_, Subalgebra.algebraMap_mem _ (⟨c, hc⟩ : g.vE.integer), 1, one_mem _, one_ne_zero, (div_one _).symm⟩
    · have hc1 : 1 ≤ g.vE c := le_of_lt (not_le.1 hc)
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      have hci : g.vE c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hc1
      refine ⟨1, one_mem _, _, Subalgebra.algebraMap_mem _ (⟨c⁻¹, hci⟩ : g.vE.integer), ?_, ?_⟩
      · exact (map_ne_zero (algebraMap g.Eb K)).2 (inv_ne_zero hc0)
      · show algebraMap g.Eb K c = 1 / algebraMap g.Eb K c⁻¹
        rw [map_inv₀, one_div, inv_inv]
  have hincl : ∀ f : M.FormField, ∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ M.incl f = a / b := by
    intro f
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF f
    exact ⟨_, mem_baseChangeSubalgebra_inclusion_of_mem M ha, _, mem_baseChangeSubalgebra_inclusion_of_mem M hb, (map_ne_zero M.incl).2 hb0, map_div₀ _ _ _⟩
  intro x
  obtain ⟨n, c, f, rfl⟩ := M.gen x
  exact Finset.sum_induction _ (fun x : K => ∃ a ∈ M.baseChangeSubalgebra A', ∃ b ∈ M.baseChangeSubalgebra A', b ≠ 0 ∧ x = a / b) hadd
    ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, (zero_div _).symm⟩ (fun i _ => hmul _ _ (hconst _) (hincl _))

theorem isAffineChart_baseChangeSubalgebra_of_spec_subset (h1 : AdjoinHasFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (M : FunctionFieldFormOver g B K) (hbO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hbL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties M.valuation)
    {X : ModelSpace g.vE K} (hXl : IsCoveredByFormCharts M X) {A' : Subalgebra M.valuation.integer M.FormField} (hA' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A')
    (hsp : spec A' ⊆ M.formSpace X) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (M.baseChangeSubalgebra A') ∧ IsChartDefinedOverForm M (M.baseChangeSubalgebra A') ∧ M.restrictSubalgebra (M.baseChangeSubalgebra A') = A' ∧ spec (M.baseChangeSubalgebra A') ⊆ X := by
  obtain ⟨hcl, hdn, hfg⟩ := isChartDefinedOverForm_baseChangeSubalgebra_of_fg h1 M hA'.1
  obtain ⟨s, -, hs, rfl⟩ := hXl
  have key : ∀ RP ∈ spec (M.baseChangeSubalgebra A'), ∃ A₀ ∈ s, RP ∈ spec A₀ := by
    intro RP hRP
    have hS : M.restrictSubalgebra RP ∈ spec A' := by
      have := restrictSubalgebra_mem_spec h4 M hcl hRP
      rwa [hdn] at this
    obtain ⟨R, hRX, hRS⟩ := hsp hS
    obtain ⟨A₀, hA₀, hR⟩ := Set.mem_iUnion₂.1 hRX
    have hl₀ : IsChartDefinedOverForm M A₀ := (hs A₀ hA₀).2
    have hS₀ : M.restrictSubalgebra RP ∈ spec (M.restrictSubalgebra A₀) := hRS ▸ restrictSubalgebra_mem_spec h4 M hl₀ hR
    have hA₀RP : A₀ ≤ RP := hl₀.le.trans (baseChangeSubalgebra_le_of_le_restrictSubalgebra M (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hS₀))
    obtain ⟨R₁, ⟨hR₁, hdom⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRP).1 hA₀RP
    have e1 : M.restrictSubalgebra RP = M.restrictSubalgebra R₁ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hbL hS₀
      (fun y hy => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR₁ hy) (dominates_restrictSubalgebra M hdom)
    have hAR₁ : M.baseChangeSubalgebra A' ≤ R₁ := baseChangeSubalgebra_le_of_le_restrictSubalgebra M (e1 ▸ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hS)
    have e2 : RP = R₁ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hbO hRP hAR₁ hdom
    exact ⟨A₀, hA₀, e2 ▸ hR₁⟩
  refine ⟨⟨hfg, exists_eq_div_baseChangeSubalgebra M hA'.2.1, fun x hx => ?_⟩, hcl, hdn, fun RP hRP => ?_⟩
  · refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_forall_mem_spec.2 fun RP hRP => ?_
    obtain ⟨A₀, hA₀, hR⟩ := key RP hRP
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalization_le hbO (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRP) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_of_mem_spec (hs A₀ hA₀).1.2.2 hR)
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 hx)
  · obtain ⟨A₀, hA₀, hR⟩ := key RP hRP
    exact Set.mem_iUnion₂.2 ⟨A₀, hA₀, hR⟩

end

end Desingularization.SemistableReduction.LevelIdeals
