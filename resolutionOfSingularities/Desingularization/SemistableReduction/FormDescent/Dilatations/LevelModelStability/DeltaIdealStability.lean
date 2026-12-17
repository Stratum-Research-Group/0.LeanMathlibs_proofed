import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DeltaInvProductIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MulInvIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ImageGrading
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealDivision
import Desingularization.SemistableReduction.SncBlowups.DeltaIdealGeneratedByMinors
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DeltaInvProdIdealStability
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.VerticalToricStructure.VerticalLocalToricProperties
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DilatationGenerators
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.HIdealDivision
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
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

variable {kk : Type u} [Field kk]

theorem deltaIdealStable_of_residueChartSpec [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hRC : ResidueChartSpec g)
    (hLevelModelStrictStability : LevelModelStrictStability g) (hH : MonomialIdealsCoherentStable g) (hP : HIdealPrincipalOfPhiEqTop g) : DeltaIdealStable g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ F' c' 𝒬 h hρ hres h𝒬
  obtain ⟨hπ, hops⟩ := ChartAxioms.isStableUnderIdealOps kk K' A.j F' c'
  have hone : c'.IsStable F'.X Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal := by
    have h0 := (hops _ _ hπ hπ).2.2 0
    have e : Desingularization.SemistableReduction.BallPresentations.powIdeal F'.π 0 = Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal := by
      funext R
      show ((Submodule.span R (F'.π R) ^ 0 : Submodule R K') : Set K') = (R : Set K')
      rw [pow_zero]
      ext z
      rw [SetLike.mem_coe, Submodule.mem_one]
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hz
        exact ⟨⟨z, hz⟩, rfl⟩
    rwa [e] at h0
  unfold deltaProdIdeal
  revert h𝒬
  induction 𝒬 with
  | nil =>
    intro _
    exact hone
  | cons x t ih =>
    intro h𝒬
    simp only [List.map_cons, List.foldr_cons]
    exact (hops _ _ (InverseProductIdealStability.deltaInvProdIdeal_isStable hBL hIL hRC hLevelModelStrictStability hH hP h hρ hres (h𝒬 x (List.mem_cons_self ..)))
      (ih fun y hy => h𝒬 y (List.mem_cons_of_mem _ hy))).2.1

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
