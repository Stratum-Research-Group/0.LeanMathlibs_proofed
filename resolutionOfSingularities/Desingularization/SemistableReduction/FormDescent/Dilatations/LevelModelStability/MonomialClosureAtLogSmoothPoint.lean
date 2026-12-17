import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ClosureIdealMonomiality
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeMonoidNonzero
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialContraction
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ComplementOfOpenZeroLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoefficientSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.EtaleFlatnessRelation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.SpecialFiberDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ValuedFieldFoundations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartMinimalPrimes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.RankOneValuationDomination
import Mathlib
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.MonomialClosureIdeal
open Desingularization.SemistableReduction.LevelIdeals.MonomialClosureIdeal
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField}

private theorem isMonomialAt_closureIdeal_of_le (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hLC : LogChartMonomialContraction.{u}) {A' S ξ : Subalgebra L.valuation.integer L.FormField}
    (hA' : IsLogChartWith L A' t e z) (hS : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') (hξ : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') (hSξ : S ≤ ξ) (hstr : MaximalIdealMonomial L ξ) :
    IsMonomialAt L (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) S := by
  obtain ⟨hPA, -⟩ := hA'.2.2.1
  have hPS : logChartAlgebra L t e z ≤ S := hPA.trans (hB.spec_iff.1 hS).2.1
  have hPξ : logChartAlgebra L t e z ≤ ξ := hPS.trans hSξ
  have hξloc := (hB.spec_iff.1 hξ).1
  let 𝔞 : Set (L.E × (Fin r → ℤ)) := polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ unitFace L t e ξ
  have h𝔞i : ∀ q ∈ 𝔞, ∀ q' ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, (q.1 * q'.1, q.2 + q'.2) ∈ 𝔞 := by
    rintro q ⟨hq, hqn⟩ q' hq'
    refine ⟨VerticalResolutionHypotheses.polytopeMonoidNonzero_mul_mem hq hq', fun hu => hqn ⟨hq, ?_⟩⟩
    have h2 := hu.2
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at h2
    refine ⟨hPξ (VerticalResolutionHypotheses.monomialTerm_mem_logChartAlgebra hq.1), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq.2, ?_⟩
    have : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q)⁻¹ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q' * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q')⁻¹ := by
      have h3 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq.2
      have h4 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq'.2
      field_simp
    rw [this]; exact ξ.mul_mem (hPξ (VerticalResolutionHypotheses.monomialTerm_mem_logChartAlgebra hq'.1)) h2.2.2
  have hN : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ = monomialIdeal L e 𝔞 ξ := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [hstr.2] at hx
      refine Submodule.span_le.2 ?_ hx
      rintro y ⟨hyN, hyM⟩
      obtain ⟨q, hq, hq0, hqU⟩ := hLM kk g g.E₀ K L A' r s m t e z hA' ξ hξ y hyM
      have hT := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0
      have hq𝔞 : q ∈ 𝔞 := ⟨⟨hq, hq0⟩, fun hu => hyN.2 (by
        have : y = y / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := (div_mul_cancel₀ _ hT).symm
        rw [this]; exact VerticalResolutionHypotheses.valuationRing_isUnitIn_mul hqU hu.2)⟩
      have h2 := Submodule.smul_mem (Submodule.span ξ {x | ∃ q ∈ 𝔞, x = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q}) (⟨_, hqU.1⟩ : ξ) (Submodule.subset_span ⟨q, hq𝔞, rfl⟩)
      have h3 : (⟨_, hqU.1⟩ : ξ) • Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = y := div_mul_cancel₀ _ hT
      rwa [h3] at h2
    · rw [← hB.nonU_add hξloc]
      refine Submodule.span_mono ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨hPξ (VerticalResolutionHypotheses.monomialTerm_mem_logChartAlgebra hq.1.1), fun hu => hq.2 ⟨hq.1, hu⟩⟩
  have hcl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ S = (S : Set L.FormField) ∩ monomialIdeal L e 𝔞 ξ := by
    rw [← hN]
    ext f
    exact ⟨fun hf => ⟨hf.1, hf.2 hSξ⟩, fun hf => ⟨hf.1, fun _ => hf.2⟩⟩
  rw [hLC kk g g.E₀ K L A' r s m t e z hA' S hS ξ hξ hSξ 𝔞 Set.diff_subset h𝔞i] at hcl
  refine VerticalResolutionHypotheses.isMonomialAt_of_eq_span hcl ?_
  rintro _ ⟨q, hq, rfl⟩
  exact VerticalResolutionHypotheses.monomialsAtPoint_mono hPS (VerticalResolutionHypotheses.monomialTerm_mem_monomialsAtPoint hq.1)

end

theorem monomialClosureAtLogSmoothPoint_of_normalizedBlowup (g : RankOneBase kk) (hNb : NormalizedBlowupAtEveryLevel g) (hLM : LogChartMonomialsUnitTimesTerm.{u}) : MonomialClosureAtLogSmoothPoint g := by
  intro A L φs 𝔰 hok hG hM ξ hstr S hS hlg
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation := varietyProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField := hNb L
  have hW : IsSeparatedVariety (levelModel A L 𝔰) := (hN.var hok.var hM.mod.idl).1
  obtain ⟨A', ⟨r, s, m, t, e, z, hA'⟩, hSA', hA'W⟩ := hlg
  have hSloc := hB.spec_iff.1 hSA'
  by_cases hSξ : S ≤ ξ
  · have hξX : ξ ∈ L.formSpace A.variety := hstr.1.1
    obtain ⟨h1, h2⟩ := subset_and_span_eq_of_isCoherentIdealSheaf hB hV hok.var hM.mod.idl hξX
    have hξW : ξ ∈ levelModel A L 𝔰 := (hN.of_princ hok.var hM.mod.idl hξX).2 (principal_of_one_mem L h1 h2 (hM.one ξ hstr.1))
    have hξA' : ξ ∈ spec A' := hV.chart_mem hW hA'W hξW (hSloc.2.1.trans hSξ)
    exact isMonomialAt_closureIdeal_of_le hB hLM (logChartMonomialContraction_of_logChartFaceIdealPrime logChartFaceIdealPrime) hA' hSA' hξA' hSξ ⟨hstr.2.1, hstr.2.2⟩
  · have hcl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ S = (S : Set L.FormField) := by
      ext f; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hSξ⟩⟩
    refine isMonomialAt_of_one_mem L (by rw [hcl]) ?_ (by rw [hcl]; exact S.one_mem)
    rw [hcl]
    apply Set.Subset.antisymm
    · intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hx
      | zero => exact S.zero_mem
      | add a b _ _ ha hb => exact S.add_mem ha hb
      | smul c w _ hw => exact S.mul_mem c.2 hw
    · exact Submodule.subset_span

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.MonomialClosureIdeal
