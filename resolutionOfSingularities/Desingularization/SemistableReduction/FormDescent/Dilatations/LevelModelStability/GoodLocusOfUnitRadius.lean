import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitRadiusGoodLocus
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelPointsLocal
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.GoodPointLifts
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PointValuationSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ValuationSubalgebras
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogSubmersiveChains
import Desingularization.SemistableReduction.FormDescent.Dilatations.StarsOfLevelModelStrata
import Desingularization.SemistableReduction.FormDescent.Dilatations.ToricRefinementStrictness
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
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
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk]

theorem memGoodLocusOfUnitRadius_of_existsFormModel (g : RankOneBase kk) (hSp : ExistsFormModelOfDefinedOverForm.{u}) (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hIS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE)
    (hNL : NormalizedBlowupAtEveryLevel g) : MemGoodLocusOfUnitRadius g := by
  intro A L φs 𝔰 hL hG hs R hR hV m hm i hAR t ht hU
  have hN := hNL L
  have hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hW : IsSeparatedVariety (levelModel A L 𝔰) := (hN.var hL.var hs.mod.idl).1
  have hRl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_variety hBL hW hR
  have hRN := hR
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hdom⟩ := hR
  obtain ⟨sp⟩ := hSp kk g g.E₀ A.K A.variety L A.F.var hL.cov
  have hsp𝒳 : sp.𝒳 = L.formSpace A.variety := by
    ext S
    constructor
    · intro hS
      obtain ⟨R0, hR0, rfl⟩ := sp.loc S hS
      exact ⟨R0, hR0, rfl⟩
    · rintro ⟨R0, hR0, rfl⟩
      exact sp.sub R0 hR0
  have hmc := m.chart i
  obtain ⟨-, hBX⟩ := sp.chart (m.A i) hmc.1 hmc.2.1 (hL.pres m hm i).1
  rw [hsp𝒳] at hBX
  obtain ⟨c, ⟨hcB, hRc⟩, -⟩ := hBL.centre hRl hAR
  have hc1 : c = R₁ := eq_of_dominates_of_mem_variety hL.var hRl (hBX hcB) hR₁ hRc hdom
  have hBR₁ : L.restrictSubalgebra (m.A i) ≤ R₁ := hc1 ▸ le_of_mem_spec_of_subalgebra hcB
  obtain ⟨R₀, hR₀, rfl⟩ := hR₁
  have htB : t ∈ L.restrictSubalgebra (m.A i) := by
    show L.incl t ∈ m.A i
    rw [ht]
    exact hmc.2.2.1.1
  have htU : IsUnitIn (L.restrictSubalgebra R₀) t := by
    by_contra hnu
    exact (hdom.2 ⟨hBR₁ htB, hnu⟩).2 hU
  have hTUnit : IsUnitIn R₀ (m.p i).T := by
    rw [← ht]
    exact (isUnitIn_restrictSubalgebra_iff_inclusion L R₀ t).1 htU
  have hAR₀ : m.A i ≤ R₀ := by
    rw [(hL.pres m hm i).1]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hBR₁ hy
  have hR₀l : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_mem_variety hBS A.F.var hR₀
  obtain ⟨R₀', ⟨hR₀', hd'⟩, -⟩ := hBS.centre hR₀l hAR₀
  have hls := A.c.unit m hm R₀ hR₀ (m.p i) ⟨i, rfl, R₀', hR₀', hd'⟩ hTUnit
  have hgood : HasLogCoordinates A.F.π R₀ := by
    have h := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToCube.hasLogCoordinates_of_logSubmersive hls
    show Nonempty (LogCoordinates R₀ (A.F.π R₀))
    rw [← hIS.pull_self A.F.var A.F.idl hR₀]
    exact h
  have hG₁ : L.restrictSubalgebra R₀ ∈ goodLocus A L φs := (hG.good R₀ hR₀).1 hgood
  have hX₁ : L.restrictSubalgebra R₀ ∈ L.formSpace A.variety := ⟨R₀, hR₀, rfl⟩
  have hN₁ : L.restrictSubalgebra R₀ ∈ levelModel A L 𝔰 :=
    (hN.of_princ hL.var hs.mod.idl hX₁).2
      ⟨1, eq_span_one_of_one_mem_of_isSeparatedVariety hL.var hs.mod.idl hX₁ (hs.one _ hG₁)⟩
  rw [eq_of_dominates_of_mem_variety hW hRl hRN hN₁ ⟨le_rfl, subset_rfl⟩ hdom]
  exact hG₁

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
