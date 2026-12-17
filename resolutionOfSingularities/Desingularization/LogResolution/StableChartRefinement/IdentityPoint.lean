import Desingularization.LogResolution.StableChartRefinement.TorusActionDisc
import Desingularization.LogResolution.StableChartRefinement.VariablesInHenselization
import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationClosure
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LogResolution.StableChartRefinement.MonomialElements
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismAction
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem norm_le_one_of_mem_centerSubalgebraAdjoin (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) {K' : IntermediateField k Ω}
    (C : ValuationChart (normValuation Ω) K') (ha : ∀ i, ‖a i‖ ≤ 1) : ∀ f ∈ centerSubalgebraSupAdjoin C a, ‖f‖ ≤ 1 := by
  let O : Subalgebra k Ω :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ hx (norm_nonneg _) hy
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      algebraMap_mem' := fun c => by
        by_cases hc : c = 0
        · simp [hc]
        · exact (hw c hc).le }
  have hB : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ O := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · have := normValuation_le_one_of_mem_centerRing C f hf
      show ‖f‖ ≤ 1
      exact_mod_cast this
    · rintro _ ⟨i, rfl⟩; exact ha i
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  have h1' : ‖h‖ = 1 := by have : ‖h‖₊ = 1 := h1; exact congrArg NNReal.toReal this
  rw [norm_div, h1', div_one]; exact hB hg

theorem val_eq_val_comp_inclusion (B B' : Subalgebra k Ω) (h : B ≤ B') : B.val = B'.val.comp (Subalgebra.inclusion h) :=
  AlgHom.ext fun _ => rfl

theorem isCenteredPoint_val_secondChart (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (ha : ∀ i, ‖a i‖ ≤ 1) :
    IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (centerSubalgebraSupAdjoin X.C₂ a).val :=
  ⟨fun f => ⟨norm_le_one_of_mem_centerSubalgebraAdjoin hw X.C₂ ha f f.2, id⟩, fun i f hf => by simp only [Subalgebra.coe_val]; rw [hf]⟩

theorem identityPoint_fst_eq_val (Z : GaussExtension Y) : (ChartDynamics.identityPoint Z).1 = (centerSubalgebraSupAdjoin X.C₁ a).val := rfl

theorem extendsToLargerChartRing_identityPoint (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (Z : GaussExtension Y) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ExtendsToLargerChartRing X (ChartDynamics.identityPoint Z).1 := by
  rw [identityPoint_fst_eq_val]
  exact ⟨centerSubalgebraAdjoin_first_le_second X, (centerSubalgebraSupAdjoin X.C₂ a).val, isCenteredPoint_val_secondChart hw ha, val_eq_val_comp_inclusion _ _ _⟩

theorem comp_val_centerSubalgebraAdjoin_of_fixes (h : Ω ≃ₐ[k] Ω) (hK : ∀ f ∈ K, h f = f) (ha : ∀ i, h (a i) = a i) (C : ValuationChart (normValuation Ω) K) :
    (h : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin C a).val = (centerSubalgebraSupAdjoin C a).val :=
  centerSubalgebraAdjoin_ext C _ _ (fun f hf => hK f (mem_field_of_mem_centerRing C f hf)) (fun i => ha i)

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
