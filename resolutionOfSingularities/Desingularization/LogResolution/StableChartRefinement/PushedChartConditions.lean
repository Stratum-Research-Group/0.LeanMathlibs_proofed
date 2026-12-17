import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.DynamicsBallAndTransport
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def StandingAssumptions (Z : GaussExtension Y) : Prop := IsLargeHahnField k Ω ∧ CompleteSpace Ω ∧ IsAlgClosed Ω ∧ Desingularization.LogResolution.IsPerfectPrimeField k ∧ ∀ i, Z.R₁.IsMultipleOfFullMonomial (allGaussVars Z i)

def IsChartRingGenerator (Z : GaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) : Prop :=
  (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)))

def PreservesNormsOn (Z : GaussExtension Y) (H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) : Prop :=
  ∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖

def IsImageCenterChart (Z : GaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  ((C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) ∧ Desingularization.LogResolution.PushedBall.IsLinkedThickChart κg ϑ C')

def HasTransportedParams (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  ∃ hr : C'.r = Z.R₁.r, ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)

def ExistsGenerators : Prop := ∀ Z : GaussExtension Y, ∃ H₀, IsChartRingGenerator Z H₀

def IsProductChartWithFullParams (Z : GaussExtension Y) (A₂ : Subalgebra k Ω) (C₂' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₂' : Subalgebra k Ω) : Prop :=
  IsAffineModel κg (normValuation Ω) K A₂ ∧ (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ ∧ IsProductChart Z A₂ C₂' A₂' ∧
    ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)

def ExistsPushedChart : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → StandingAssumptions Z → ∀ A₂ C₂' A₂', IsProductChartWithFullParams Z A₂ C₂' A₂' → ∀ H₀, IsChartRingGenerator Z H₀ → ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecialisationAt Z j c ϑ → PreservesNormsOn Z H ϑ → ∃ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, IsImageCenterChart Z H₀ ϑ C' ∧ HasTransportedParams Z ϑ C'

def PushedChartDenOver : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → StandingAssumptions Z → ∀ H₀, IsChartRingGenerator Z H₀ → ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecialisationAt Z j c ϑ → PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, IsImageCenterChart Z H₀ ϑ C' → HasTransportedParams Z ϑ C' →
    C'.HasMonomialDenominators (((adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map ϑ)

def PushedChartHenselizationContains : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → StandingAssumptions Z → IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ A₂ C₂' A₂', IsAffineModel κg (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ →
  IsProductChart Z A₂ C₂' A₂' → (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)) →
  (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (allGaussVars Z) ∪ Set.range C₂'.x ∪ Z₁))) →
  ∀ H₀, IsChartRingGenerator Z H₀ → ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecialisationAt Z j c ϑ → PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, IsImageCenterChart Z H₀ ϑ C' → HasTransportedParams Z ϑ C' →
    (∀ f ∈ A₂', f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧
    (∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1)

def PushedRatRankEq : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → StandingAssumptions Z → ∀ A₂ C₂' A₂', IsProductChartWithFullParams Z A₂ C₂' A₂' → ∀ H₀, IsChartRingGenerator Z H₀ →
  ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ, IsSpecialisationAt Z j c ϑ → PreservesNormsOn Z H ϑ →
    Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) = Z.R₁.r

def PushedRatRankLowerBound : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → StandingAssumptions Z → ∀ H₀, IsChartRingGenerator Z H₀ → ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ, IsSpecialisationAt Z j c ϑ → PreservesNormsOn Z H ϑ →
  Z.R₁.r ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) ϑ.fieldRange)

def PushedRatRankLeRatRank : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → StandingAssumptions Z → ∀ A₂ C₂' A₂', IsProductChartWithFullParams Z A₂ C₂' A₂' → ∀ c ϑ, IsSpecialisationAt Z j c ϑ →
  Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))

def RatRankAdjoinLe : Prop := ∀ Z : GaussExtension Y, StandingAssumptions Z →
  Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) ≤ Z.R₁.r

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
