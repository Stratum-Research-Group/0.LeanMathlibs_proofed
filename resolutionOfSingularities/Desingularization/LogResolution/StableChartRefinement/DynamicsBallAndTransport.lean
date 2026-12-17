import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.SpecializationCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def GenericSpecialisationPreservesNorms : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k →
  ∀ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∃ c : Fin X.e → Polynomial k, ∀ ϑ, IsSpecialisationAt Z j c ϑ → ∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖

def IsTransportOf (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (z : Ω) (w : Ω) : Prop :=
  ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = z ∧ ϑ f = w

def PushDownChartExists : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k →
  (∀ i, Z.R₁.IsMultipleOfFullMonomial (allGaussVars Z i)) → IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation Ω) K.val a 1 → ∀ A₂ C₂' A₂', IsAffineModel κg (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ →
  IsProductChart Z A₂ C₂' A₂' → (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)) →
  (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (allGaussVars Z) ∪ Set.range C₂'.x ∪ Z₁))) →
  ∃ (H₀ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
    (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) ∧
    ∀ c ϑ, IsSpecialisationAt Z j c ϑ → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
      ∃ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, ((C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) ∧ Desingularization.LogResolution.PushedBall.IsLinkedThickChart κg ϑ C') ∧
        (∃ hr : C'.r = Z.R₁.r, ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) ∧
        (∀ f ∈ A₂', f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧
        C'.HasMonomialDenominators (((adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map ϑ) ∧
        (∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
          ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1)

def DynamicsBallEqUnitBall : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)), D.Lev = levelSet Z → D.Θ = thetaMap Z true →
  D.Θi = thetaMap Z false → D.Close = IsClose Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOverChartPoint Z → D.Gen = IsGenericParam Z → D.b1 = SameChartBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → (∀ i, Z.R₁.IsMultipleOfFullMonomial (allGaussVars Z i)) →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 →
  ∀ H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
    (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) →
  ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ, IsSpecialisationAt Z j c ϑ → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
    ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, ((C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) ∧ Desingularization.LogResolution.PushedBall.IsLinkedThickChart κg ϑ C') →
    (∃ hr : C'.r = Z.R₁.r, ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) →
    (∀ f ∈ X.C₂.R, f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) → (∀ i, allGaussVars Z i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) →
    (∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1) →
    (∀ i, ∃ e : Fin C'.r → ℤ, allGaussVars Z i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖allGaussVars Z i / ∏ l, C'.x l ^ e l‖ = 1) →
    ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R → ∀ P : Point Z,
      P ∈ D.disc (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = π z

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
