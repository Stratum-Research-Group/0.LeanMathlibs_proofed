import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.AdjoinVariables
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

def IsSpecialisationAt (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) : Prop :=
  (∀ π₂ : centerSubring X.C₂ →+* Ω, (∀ b : centerSubring X.C₂, π₂ b = ((b : K) : Ω)) → ∀ (b : centerSubring X.C₁)
      (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) →
        ϑ f = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * (constantsAtRatio Z j c i / Y.u)) b) ∧
    ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = allGaussVars Z i → ϑ f = allGaussVars Z i

def IsProductChart (Z : GaussExtension Y) (A₂ : Subalgebra k Ω) (C₂' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₂' : Subalgebra k Ω) : Prop :=
  IsAffineModel κg (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) A₂' ∧ (C₂'.R : Set Ω) = centerLocalization (normValuation Ω) A₂' ∧
    C₂'.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) ∧ (∀ i, C₂'.IsMonomial (X.C₂.x i)) ∧
    (∀ i, C₂'.IsMonomial (allGaussVars Z i)) ∧ ((X.ν₂ : K) : Ω) / Y.u ∈ C₂'.R ∧ X.C₂.R ≤ C₂'.R

def ProductChartExists : Prop := ∀ (Z : GaussExtension Y), IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → ∀ A₂ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) K A₂ →
  (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ → ∃ C₂' A₂', IsProductChart Z A₂ C₂' A₂'

def SpecialisationExists : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k →
  ∀ c : Fin X.e → Polynomial k, ∃ ϑ, IsSpecialisationAt Z j c ϑ

def MapsIntoHenselizationOfProductChart : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k →
  ∀ A₂ C₂' A₂', IsAffineModel κg (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ → IsProductChart Z A₂ C₂' A₂' →
  ∀ c ϑ, IsSpecialisationAt Z j c ϑ → ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ adjoinVars Z → ϑ f ∈ localHenselization κg (normValuation Ω) C₂'.R

def IsPushDownChart (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (C₂' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (A₂' : Subalgebra k Ω) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) : Prop :=
    IsLinkedThickChart κg ϑ C' ∧
    (∀ f ∈ A₂', f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧
    C'.HasMonomialDenominators (((adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map ϑ) ∧
    (∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1) ∧
    ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R → ∀ P : Point Z,
      P ∈ D.disc (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = π z

def SpecialisationChartExists : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)), D.Lev = levelSet Z → D.Θ = thetaMap Z true →
  D.Θi = thetaMap Z false → D.Close = IsClose Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOverChartPoint Z → D.Gen = IsGenericParam Z → D.b1 = SameChartBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → (∀ i, Z.R₁.IsMultipleOfFullMonomial (allGaussVars Z i)) →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 →
  IsValuedFunctionFieldOverGround κg K →
  ∀ A₂ C₂' A₂', IsAffineModel κg (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ → IsProductChart Z A₂ C₂' A₂' →
  (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)) →
  (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (allGaussVars Z) ∪ Set.range C₂'.x ∪ Z₁))) →
  ∃ c ϑ, IsSpecialisationAt Z j c ϑ ∧ ∃ C', IsPushDownChart Z D C₂' A₂' ϑ C'

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
