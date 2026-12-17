import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PowerSeriesFlow
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ToricRefinementPredicates
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.PushedBall (adjoinTuple IsGaussTuple)

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsFlowTranslate {L : IntermediateField k Ω} (A : PowerSeriesFlow L) {B : Subalgebra k Ω} (z : B) (c : Ω) (Z : Set Ω) (π π' : B →ₐ[k] Ω) : Prop :=
  (∀ f : B, (f : Ω) ∈ Z → π' f = π f) ∧ ∀ (f : L) (f' : B), (f : Ω) ∈ A.Sg → (f : Ω) = f' →
    ∃ co : ℕ → B, (∀ e, (co e : Ω) = A.coeff e f) ∧ HasSum (fun e => π (co e) * (π z * c) ^ e) (π' f')

def RingAlphaBetaBallCriterion : Prop := ∀ [CompleteSpace Ω] [IsAlgClosed Ω] (κ : Subfield Ω) (L : IntermediateField k Ω)
  (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R) (Z : Set Ω), (A.Sg : Set Ω) ⊆ C.R → (z : Ω) ≠ 0 → ‖(z : Ω)‖ < 1 →
  C.IsMonomial (z : Ω) → (∃ A₀ : Subalgebra k Ω, IsAffineModel κ (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominators A₀) →
  (∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R) →
  (ScaledCoeffsMemCenterRing A C (z : Ω) → ∀ π, Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') ∧
  ((∀ π, Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ < 1 → ∃ π', Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') →
      ∃ C', Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsToricRefinement C C' ∧ ScaledCoeffsMemCenterRing A C' (z : Ω)) ∧
  (ScaledCoeffsMemCenterRing A C (z : Ω) → (ExistsScaledCoeffNormOne A C (z : Ω) ↔ ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π'))

def ThickUniformizationToricStable : Prop := ∀ (L : IntermediateField k Ω) (A : PowerSeriesFlow L) (C C' : ValuationChart (normValuation Ω) L) (z : Ω), Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsToricRefinement C C' → z ∈ C.R →
  ‖z‖ < 1 → ScaledCoeffsMemCenterRing A C z → ScaledCoeffsMemCenterRing A C' z ∧ (ExistsScaledCoeffNormOne A C z → ExistsScaledCoeffNormOne A C' z)

def HenselianChartStability : Prop := ∀ [CompleteSpace Ω] [IsAlgClosed Ω] (κ : Subfield Ω) (L : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω)
  (A : PowerSeriesFlow L) (z : Ω) (j : Fin N) (g : Ω ≃ₐ[k] Ω) (C : ValuationChart (normValuation Ω) L), IsThick (normValuation Ω) L → IsGaussTuple (normValuation Ω) L.val a 1 →
  (∀ y, ‖g y‖ = ‖y‖) → IsFormalFlowAutomorphism (a := a) A z j g → IsStableOnHenselization κ C a g →
  (∃ A₀ : Subalgebra k Ω, IsAffineModel κ (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominators A₀) →
  (A.Sg : Set Ω) ⊆ C.R → z ∈ C.R → ‖z‖ < 1 → ScaledCoeffsMemCenterRing A C z

def InfLogJacobianNormEqOneOfNoParams : Prop := ∀ [CompleteSpace Ω] [IsAlgClosed Ω] (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.c = 0 → C.infLogJacobianNorm = 1

def DenseValueGroupOfParamCoords : Prop := ∀ [CompleteSpace Ω] (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κ → C.c ≠ 0 →
  HasLocalMonomialization κ (normValuation Ω) K → IsThick (normValuation Ω) K → ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r ∈ K, a < ‖r‖₊ ∧ ‖r‖₊ < b

end Desingularization.LogResolution.FormalFlows
