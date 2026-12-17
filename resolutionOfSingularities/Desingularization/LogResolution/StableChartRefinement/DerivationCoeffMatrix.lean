import Desingularization.LogResolution.StableChartRefinement.KaehlerDifferentialCoords
import Desingularization.HenselianFunctions.DeterminantNearOne
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleCenterRing
import Desingularization.LogResolution.StableChartRefinement.PushedJacobianBound
import Desingularization.HenselianFunctions.DualNumberEvaluation
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.NewtonPolynomial
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTuple
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

noncomputable def nuInField {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : K := ⟨C.logNormalizer i, C.mem_of_mem_centerRing (LogNormalizer.logNormalizer_mem_centerRing C i)⟩

noncomputable def derivationCoeff (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (l : C.CoordinateIndex) (f : K) : K :=
  ⟨d l f, ((hD K C).2 d hd).2.2.1 l f⟩ / nuInField C l

theorem coe_derivationCoeff (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (l : C.CoordinateIndex) (f : K) :
    ((derivationCoeff hD C hd l f : K) : Ω) = d l f / C.logNormalizer l := rfl

theorem derivationMatrix_eq_mul_derivationCoeffMatrix (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K E : IntermediateField k Ω} (C₁ C'' : ValuationChart (normValuation Ω) K)
    {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivations d) (P : K →ₐ[k] Ω) (hPE : ∀ f, P f ∈ E)
    (Dr : C₁.CoordinateIndex → Derivation k E Ω) :
    (of fun i j => Dr i ⟨P (coordInField C₁ j), hPE _⟩ / P (nuInField C₁ j)) =
      (of fun i i' => Dr i ⟨P (coordInField C'' (chartIdxEquiv C₁ C'' i')), hPE _⟩ / P (nuInField C'' (chartIdxEquiv C₁ C'' i'))) *
      (of fun i' j => P (derivationCoeff hD C'' hd (chartIdxEquiv C₁ C'' i') (coordInField C₁ j) / nuInField C₁ j * nuInField C'' (chartIdxEquiv C₁ C'' i'))) := by
  ext i j
  simp only [of_apply, mul_apply]
  rw [apply_algHom_eq_sum_mul_apply_coordInField hD C'' hd (derivationCoeff hD C'' hd) (fun l f => coe_derivationCoeff hD C'' hd l f) P hPE (Dr i) (coordInField C₁ j),
    Finset.sum_div]
  refine (Fintype.sum_equiv (chartIdxEquiv C₁ C'') _ _ fun i' => ?_).symm
  have hn : P (nuInField C'' (chartIdxEquiv C₁ C'' i')) ≠ 0 := by
    intro h
    have h' : nuInField C'' (chartIdxEquiv C₁ C'' i') = 0 := (map_eq_zero_iff P P.toRingHom.injective).1 h
    exact logNormalizer_ne_zero C'' _ (congrArg Subtype.val h')
  simp only [Matrix.of_apply]
  rw [map_mul, map_div₀]
  field_simp

end Desingularization.LogResolution.PushedBall.DerivationExtension
