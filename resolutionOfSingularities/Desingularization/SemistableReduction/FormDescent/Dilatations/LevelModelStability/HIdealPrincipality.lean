import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealPrincipalityConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealDivision
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialsUnitTimesTerm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialContraction
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialsAtPointSpan
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeMonoidNonzero
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.HIdealDivision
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
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.VerticalToricStructure.VerticalLocalToricProperties
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DilatationGenerators
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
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
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk]

theorem exists_generator_idealOfMonomial_of_one_mem (g : RankOneBase kk) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField)
    (ξ : Subalgebra L.valuation.integer L.FormField) (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (hS : VerticalSetting A L 𝔰 G Y ξ φ) (x : L.FormField) (hx : x ∈ monomialsAtPoint L ξ)
    (R : Subalgebra L.valuation.integer L.FormField) (hR : R ∈ Y) (hRξ : R ≤ ξ) (h1 : (1 : L.FormField) ∈ φ R) :
    ∃ h₀ ∈ monomialMultipleIdeal L ξ x R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (h₀ / x) ∧ ∀ h ∈ monomialMultipleIdeal L ξ x R, h / h₀ ∈ R := by
  have hD : IsDiscreteBase L.valuation := isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase hD
  have hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation := varietyProperties_of_isDiscreteBase hD
  obtain ⟨hRG, hcut⟩ := hS.mem_good_and_cut_of_one_mem_boundary R hR hRξ h1
  obtain ⟨A', ⟨r, s, m, t, e, z, hA⟩, hRA', hA'G⟩ := hS.gok.lg R hRG
  have hA'R : A' ≤ R := (hB.spec_iff.1 hRA').2.1
  have hGX : G ⊆ L.formSpace A.variety := hS.gok.op.1
  have hξA' : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' :=
    hV.chart_mem hS.ok.var (hA'G.trans hGX) (hGX hS.memG) (hA'R.trans hRξ)
  obtain ⟨q, hq, hq0, hu⟩ := logChartMonomialsUnitTimesTerm_of_logChartFaceIdealPrime logChartFaceIdealPrime kk g g.E₀ A.K L A' r s m t e z hA ξ hξA' x hx
  have hq' : q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t := ⟨hq, hq0⟩
  have hx0 : x ≠ 0 := hx.2.1
  have hh0R : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ R := monomialTerm_mem_of_le_of_isLogChartWith L hA hA'R hq
  have hh00 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ≠ 0 := fun h0 => hu.2.1 (by rw [h0, div_zero])
  have hinv : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q / x = (x / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q)⁻¹ := by rw [inv_div]
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q / x) := by
    rw [hinv]
    exact ⟨hu.2.2, inv_ne_zero hu.2.1, by rw [inv_inv]; exact hu.1⟩
  have hmem : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ monomialMultipleIdeal L ξ x R := by
    refine ⟨hh0R, fun ν hν _ => ?_⟩
    have hν : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q / x ∈ ν := hν.1 hU.1
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hν⟩, ?_⟩
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q / x * x = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q
    rw [div_mul_cancel₀ _ hx0]
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q, hmem, hU, fun h hh => ?_⟩
  have hhx : h / x ∈ ξ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.hIdealDivMemBelow g A L 𝔰 G Y ξ φ hS x hx R hR hRξ h hh
  have hhq : h / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ ξ := by
    have : h / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = h / x * (x / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) := by field_simp
    rw [this]; exact ξ.mul_mem hhx hu.1
  let 𝔞 : Set (L.E × (Fin r → ℤ)) := {p | p = q ∨ ∃ w ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, p = (q.1 * w.1, q.2 + w.2)}
  have h𝔞 : 𝔞 ⊆ polytopeMonoidNonzero L.toDiscreteSubfieldOver t := by
    rintro p (rfl | ⟨w, hw, rfl⟩)
    · exact hq'
    · exact VerticalResolutionHypotheses.polytopeMonoidNonzero_mul_mem hq' hw
  have h𝔞i : ∀ p ∈ 𝔞, ∀ p' ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, (p.1 * p'.1, p.2 + p'.2) ∈ 𝔞 := by
    rintro p (rfl | ⟨w, hw, rfl⟩) p' hp'
    · exact Or.inr ⟨p', hp', rfl⟩
    · refine Or.inr ⟨(w.1 * p'.1, w.2 + p'.2), VerticalResolutionHypotheses.polytopeMonoidNonzero_mul_mem hw hp', ?_⟩
      simp only [mul_assoc, add_assoc]
  have hin : h ∈ (R : Set L.FormField) ∩ monomialIdeal L e 𝔞 ξ := by
    refine ⟨hh.1, ?_⟩
    have : h = (h / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := by field_simp
    rw [this]
    exact Submodule.smul_mem _ (⟨_, hhq⟩ : ξ) (Submodule.subset_span ⟨q, Or.inl rfl, rfl⟩)
  rw [logChartMonomialContraction_of_logChartFaceIdealPrime logChartFaceIdealPrime kk g g.E₀ A.K L A' r s m t e z hA R hRA' ξ hξA' hRξ 𝔞 h𝔞 h𝔞i] at hin
  have hgen : ∀ y ∈ {y | ∃ p ∈ {p | p ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t ∧ ∃ u ∈ unitFace L t e ξ, (p.1 * u.1, p.2 + u.2) ∈ 𝔞}, y = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p},
      y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q} := by
    rintro y ⟨p, ⟨hp, u, hu', hpu⟩, rfl⟩
    have huR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u) := by
      by_contra hn
      have := hcut _ (monomialTerm_mem_monomialsAtPoint L hA hA'R hu'.1) hn
      exact this.2 hu'.2
    have hu0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u ≠ 0 := huR.2.1
    have hmul := monomialTerm_mul e p u
    have hp' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (p.1 * u.1, p.2 + u.2) * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u)⁻¹ := by
      rw [hmul]; field_simp
    refine Submodule.mem_span_singleton.2 ?_
    rcases hpu with hpu | ⟨w, hw, hpu⟩
    · refine ⟨⟨_, huR.2.2⟩, ?_⟩
      show (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u)⁻¹ * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p
      rw [hp', hpu, mul_comm]
    · refine ⟨⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e w * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u)⁻¹, R.mul_mem (monomialTerm_mem_of_le_of_isLogChartWith L hA hA'R hw.1) huR.2.2⟩, ?_⟩
      show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e w * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u)⁻¹ * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p
      rw [hp', hpu, monomialTerm_mul]; ring
  have hspan : h ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q} := by
    have hle := Submodule.span_le.2 hgen
    exact hle hin
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hspan
  have hc' : (c : L.FormField) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = h := hc
  rw [← hc', mul_div_assoc, div_self hh00, mul_one]
  exact c.2

theorem hIdealPrincipalOfPhiEqTop (g : RankOneBase kk) : HIdealPrincipalOfPhiEqTop g := by
  intro A L 𝔰 G Y ξ φ hS x hx R hR hRξ h1
  exact exists_generator_idealOfMonomial_of_one_mem g A L 𝔰 G Y ξ φ hS x hx R hR hRξ h1

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
