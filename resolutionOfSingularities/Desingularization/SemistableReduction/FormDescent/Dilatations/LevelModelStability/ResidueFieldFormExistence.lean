import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FormChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LargeResidueFieldForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EventuallyFormModel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SubalgebraNormalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedSpaceNormalization
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.NonemptyResidueFieldForm
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

universe u

section

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} {D : NormalizedResidueFrame A ξ c} {L : FunctionFieldForm g A.K} {Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L}

theorem residueImage_eq_baseChangeSubalgebra (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd) {O : Subalgebra g.vE.integer A.K} (hO : IsChartDefinedOverForm L O) (hOξ : O ≤ ξ) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage D.ρ O = Fm.toFunctionFieldForm.baseChangeSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage (vk := L.valuation) (K' := Rd.KT) Rd.ρs (L.restrictSubalgebra O)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := Desingularization.SemistableReduction.LevelSubrings.ResidueImage.mem_residueImage.1 hx
    have key : ∀ y ∈ L.baseChangeSubalgebra (L.restrictSubalgebra O), ∃ h : y ∈ ξ,
        D.ρ ⟨y, h⟩ ∈ Fm.toFunctionFieldForm.baseChangeSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage (vk := L.valuation) (K' := Rd.KT) Rd.ρs (L.restrictSubalgebra O)) := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        refine ⟨hOξ hw, Algebra.subset_adjoin ⟨Rd.ρs ⟨w, hOξ hw⟩, Desingularization.SemistableReduction.LevelSubrings.ResidueImage.apply_mem_residueImage _ hw, ?_⟩⟩
        exact Fm.tie ⟨w, hOξ hw⟩
      | algebraMap r =>
        refine ⟨ξ.algebraMap_mem r, ?_⟩
        have e : D.ρ ⟨algebraMap g.vE.integer A.K r, ξ.algebraMap_mem r⟩ =
            algebraMap g.vE.integer D.K' r := D.ρ.commutes r
        rw [e]
        exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy =>
        obtain ⟨h1, h2⟩ := hx
        obtain ⟨h3, h4⟩ := hy
        refine ⟨ξ.add_mem h1 h3, ?_⟩
        have e : D.ρ ⟨x + y, ξ.add_mem h1 h3⟩ = D.ρ ⟨x, h1⟩ + D.ρ ⟨y, h3⟩ :=
          map_add D.ρ ⟨x, h1⟩ ⟨y, h3⟩
        rw [e]
        exact add_mem h2 h4
      | mul x y _ _ hx hy =>
        obtain ⟨h1, h2⟩ := hx
        obtain ⟨h3, h4⟩ := hy
        refine ⟨ξ.mul_mem h1 h3, ?_⟩
        have e : D.ρ ⟨x * y, ξ.mul_mem h1 h3⟩ = D.ρ ⟨x, h1⟩ * D.ρ ⟨y, h3⟩ :=
          map_mul D.ρ ⟨x, h1⟩ ⟨y, h3⟩
        rw [e]
        exact mul_mem h2 h4
    rw [hO] at hf
    exact (key f hf).2
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨f, hf, rfl⟩ := Desingularization.SemistableReduction.LevelSubrings.ResidueImage.mem_residueImage.1 hz
    have e : Fm.toFunctionFieldForm.incl (Rd.ρs f) = D.ρ (L.restrictSubalgebraHom ξ f) := Fm.tie f
    rw [SetLike.mem_coe, e]
    exact Desingularization.SemistableReduction.LevelSubrings.ResidueImage.apply_mem_residueImage _ hf

theorem isChartDefinedOverForm_residueImage_and_restrict_eq (h1 : AdjoinHasForm.{u}) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd) {O : Subalgebra g.vE.integer A.K} (hO : IsChartDefinedOverForm L O) (hOξ : O ≤ ξ)
    (hfg : (L.restrictSubalgebra O).FG) :
    IsChartDefinedOverForm Fm.toFunctionFieldForm (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage D.ρ O) ∧ Fm.toFunctionFieldForm.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage D.ρ O) = Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage Rd.ρs (L.restrictSubalgebra O) := by
  obtain ⟨t, ht⟩ := Desingularization.SemistableReduction.LevelSubrings.ResidueImage.fg_residueImage (ρ := Rd.ρs) hfg (restrictSubalgebra_le_restrictSubalgebra L hOξ)
  have e : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage D.ρ O = Algebra.adjoin g.vE.integer (Fm.toFunctionFieldForm.incl '' (t : Set Fm.toFunctionFieldForm.FormField)) := by
    rw [residueImage_eq_baseChangeSubalgebra Fm hO hOξ, ← ht]
    exact baseChange_adjoin Fm.toFunctionFieldForm (t : Set Fm.toFunctionFieldForm.FormField)
  obtain ⟨a, b⟩ := h1 kk g D.K' Fm.toFunctionFieldForm t
  rw [e]
  exact ⟨a, b.trans ht⟩

end

theorem residueFieldForm_of_fieldFormExists {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hd : FieldFormsDirected.{u}) (hX : FieldFormExists.{u})
    (h0 : HasFormMonotoneOverSubfield.{u}) (h1 : AdjoinHasForm.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (hl : ExistsPrimeLyingOverOverSubfield.{u}) (hNL : FormOfNormalizationEqIntegralClosure.{u})
    (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hNF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite g.vE)
    (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hVL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) : EventuallyResidueSpaceEqForm g := by
  intro A ξ c D a₁ hin
  have hn : Nonempty (FunctionFieldForm g A.K) := nonempty_functionFieldForm hX (isFunctionField_of_equivariantVariety A.F)
  have hnT : Nonempty (FunctionFieldForm g D.K') := nonempty_functionFieldForm hX D.ff
  have dir := (hd kk g A.K).1
  have hSpA := eventuallyLarge_nonempty_formModel A.variety A.F.var hn
  obtain ⟨L₀, hL₀⟩ := id hSpA
  obtain ⟨sp₀⟩ := hL₀ L₀ le_rfl
  obtain ⟨𝒮, hfin, hch, hcov⟩ := sp₀.cov
  have hsub : ∀ O ∈ 𝒮, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ A.variety := fun O hO R hR =>
    hcov ▸ Set.mem_iUnion₂.2 ⟨O, hO, hR⟩
  have hN : EventuallyLarge fun LT : FunctionFieldForm g D.K' => ∀ O ∈ 𝒮, O ≤ ξ →
      IsChartDefinedOverForm LT (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage D.ρ O)) := by
    refine EventuallyLarge.forall_of_finite hnT (hd kk g D.K').1 hfin
      (P := fun O LT => O ≤ ξ → IsChartDefinedOverForm LT (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage D.ρ O))) fun O hO => ?_
    by_cases hOξ : O ≤ ξ
    · exact eventuallyLarge_mono (eventually_formChart_of_fg hd h1 hnT
        (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties.mem_spec_and_isAffineChart_normalization hVo hNF D.res.res A.F.var hin.mem (hch O hO).1 (hsub O hO) hOξ).2.1)
        fun _ h _ => h
    · exact ⟨hnT.some, fun _ _ h => absurd h hOξ⟩
  refine eventuallyLarge_mono (EventuallyLarge.and dir (eventually_ge L₀) (EventuallyLarge.and dir hSpA (eventuallyLarge_forall_residueFieldForm hd D hn hN)))
    fun L hL Rd Fm => ?_
  obtain ⟨hL₀L, ⟨sp⟩, hNL'⟩ := hL
  have hlev : ∀ O ∈ 𝒮, IsChartDefinedOverForm L O := fun O hO => (h0 kk g g.E₀ A.K L₀ L hL₀L).1 O (hch O hO).2
  have hchs : ∀ O ∈ 𝒮, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra O) := fun O hO =>
    (sp.chart O (hch O hO).1 (hsub O hO) (hlev O hO)).1
  have hvar : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (L.formSpace A.variety) := spread_space_eq_formSpace sp ▸ sp.var
  have hcovs : L.formSpace A.variety = ⋃ O' ∈ L.restrictSubalgebra '' 𝒮, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O' := by
    rw [hcov, formSpace_biUnion, Set.biUnion_image]
    exact Set.iUnion_congr fun O => Set.iUnion_congr fun hO => formSpace_spec h4 hl L (hlev O hO)
  ext R'
  rw [mem_residueSpace_iff_of_chart_cover (hBL L.toDiscreteSubfieldOver) (hVL L.toDiscreteSubfieldOver) Rd.res hvar ⟨ξ, hin.mem, rfl⟩
    (by rintro _ ⟨O, hO, rfl⟩; exact hchs O hO) hcovs R', D.res.X_eq]
  have hkey : ∀ O ∈ 𝒮, O ≤ ξ → Fm.toFunctionFieldForm.formSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage D.ρ O))) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage Rd.ρs (L.restrictSubalgebra O))) := by
    intro O hO hOξ
    obtain ⟨a, b⟩ := isChartDefinedOverForm_residueImage_and_restrict_eq h1 Fm (hlev O hO) hOξ (hchs O hO).1
    rw [formSpace_spec h4 hl Fm.toFunctionFieldForm (hNL' Rd Fm O hO hOξ)]
    congr 1
    ext y
    rw [hNL kk g D.K' Fm.toFunctionFieldForm _ a (hNL' Rd Fm O hO hOξ) y, b]
    exact (Desingularization.SemistableReduction.LevelSubrings.ResidueImage.mem_normalization (hBL L.toDiscreteSubfieldOver)).symm
  constructor
  · rintro ⟨_, ⟨O, hO, rfl⟩, hOξ, h⟩
    have hOξ' := (restrictSubalgebra_le_restrictSubalgebra_iff L (hlev O hO)).1 hOξ
    rw [← hkey O hO hOξ'] at h
    obtain ⟨R'', hR'', rfl⟩ := h
    exact ⟨R'', (mem_residueSpace_iff_of_chart_cover hBo hVo D.res.res A.F.var hin.mem (fun O hO => (hch O hO).1) hcov R'').2
      ⟨O, hO, hOξ', hR''⟩, rfl⟩
  · rintro ⟨R'', hR'', rfl⟩
    obtain ⟨O, hO, hOξ, h⟩ :=
      (mem_residueSpace_iff_of_chart_cover hBo hVo D.res.res A.F.var hin.mem (fun O hO => (hch O hO).1) hcov R'').1 hR''
    refine ⟨L.restrictSubalgebra O, ⟨O, hO, rfl⟩, restrictSubalgebra_le_restrictSubalgebra L hOξ, ?_⟩
    rw [← hkey O hO hOξ]
    exact ⟨R'', h, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
