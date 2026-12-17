import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.CoordinateFamilyTransport
import Desingularization.SemistableReduction.StableCharts.DescentCharts
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsChartExpNegEpsOneOfNotPosCorank : Prop := ∀ [Desingularization.PerfectBaseField k] [IsAlgClosed Ω], (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) →
  ∀ (K : IntermediateField k Ω), HasLocalMonomialization (normValuation Ω) K → ¬ HasPosCorank (normValuation Ω) K → ∀ A, IsAffineModel (normValuation Ω) K A →
  ∃ C : MonomialChart (normValuation Ω) K, C.HasMonomialDenominatorsOver A ∧ C.infLogJacobianValuation = 1

def RingAlphaBetaOfToricRefinement : Prop := ∀ [Desingularization.PerfectBaseField k] [IsAlgClosed Ω], (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) →
  ∀ (L : IntermediateField k Ω) (A : FormalFlow L) (C C' : MonomialChart (normValuation Ω) L) (z : Ω), IsToricRefinement C C' → z ∈ C.R → ‖z‖ < 1 →
  ScaledCoeffsInChart A C z → ScaledCoeffsInChart A C' z ∧ (HasUnitScaledCoeff A C z → HasUnitScaledCoeff A C' z)

def HasSumCoordinateSeriesLetterExtension : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω → ∀ (L : IntermediateField k Ω)
  (A : FormalFlow L) (z : L) (ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) L) Ω 1),
  (∀ P s, IsOverValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : L), (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z * s 0) ^ e) (ℓ.act P s f)) →
  ∀ (C₁ C₂ : MonomialChart (normValuation Ω) L) (ν : chartSubring C₂) (T : (MvPolynomial (Fin 1) (chartSubring C₂) →+* Ω) → (chartSubring C₁ →+* Ω)),
  IsMonomialActionExtension ℓ C₁ C₂ ν T → (A.Sg : Set Ω) ⊆ C₁.R → ∀ zν : chartSubring C₂, (zν : L) * (ν : L) = z → ‖((zν : L) : Ω)‖ < 1 →
  ∀ (π₂ : chartSubring C₂ →+* Ω) (σ : Ω), Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (chartSubring C₂) 1) (Desingularization.HenselianFunctions.evalPoint π₂ fun _ => σ) →
  ∀ (b : chartSubring C₁) (co : ℕ → chartSubring C₂), (b : Ω) ∈ A.Sg → (∀ e, ((co e : L) : Ω) = A.coeff e b) →
    HasSum (fun e => π₂ (co e) * (π₂ zν * σ) ^ e) (T (Desingularization.HenselianFunctions.evalPoint π₂ fun _ => σ) b)

end Desingularization.SemistableReduction.FormalFlows
