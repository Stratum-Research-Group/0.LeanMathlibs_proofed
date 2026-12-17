import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FlowExtension
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def ExistsChartExpNegEpsEqOne : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω], (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) →
  ∀ (K : IntermediateField k Ω), HasLocalMonomialization κg (normValuation Ω) K → ¬ CorankPos κg K → ∀ A, IsAffineModel κg (normValuation Ω) K A →
  ∃ C : ValuationChart (normValuation Ω) K, C.HasMonomialDenominators A ∧ C.infLogJacobianNorm = 1

def ScaledCoeffsOfToricRefinement : Prop := ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω], (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) →
  ∀ (L : IntermediateField k Ω) (A : FormalFlow L) (C C' : ValuationChart (normValuation Ω) L) (z : Ω), IsToricRefinement C C' → z ∈ C.R → ‖z‖ < 1 →
  ScaledCoeffsIntegral A C z → ScaledCoeffsIntegral A C' z ∧ (ExistsScaledCoeffUnit A C z → ExistsScaledCoeffUnit A C' z)

def FlowLetterEvalAtAdmissiblePoint : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω → ∀ (L : IntermediateField k Ω)
  (A : FormalFlow L) (z : L) (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) L) Ω 1),
  (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : L), (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z * s 0) ^ e) (ℓ.act P s f)) →
  ∀ (C₁ C₂ : ValuationChart (normValuation Ω) L) (ν : centerSubring C₂) (T : (MvPolynomial (Fin 1) (centerSubring C₂) →+* Ω) → (centerSubring C₁ →+* Ω)),
  ℓ.gr = groundComapSubfield κg L → C₁.IsCenterOfFiniteType κg → IsFull (normValuation Ω) L → IsSmall L → IsHenselianLetterExtension ℓ C₁ C₂ ν T → (A.Sg : Set Ω) ⊆ C₁.R → ∀ zν : centerSubring C₂, (zν : L) * (ν : L) = z → ‖((zν : L) : Ω)‖ < 1 →
  ∀ (π₂ : centerSubring C₂ →+* Ω) (σ : Ω), Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (centerSubring C₂) 1) (Desingularization.HenselianFunctions.evalPoint π₂ fun _ => σ) →
  ∀ (b : centerSubring C₁) (co : ℕ → centerSubring C₂), (b : Ω) ∈ A.Sg → (∀ e, ((co e : L) : Ω) = A.coeff e b) →
    HasSum (fun e => π₂ (co e) * (π₂ zν * σ) ^ e) (T (Desingularization.HenselianFunctions.evalPoint π₂ fun _ => σ) b)

end Desingularization.LogResolution.PushedBall
