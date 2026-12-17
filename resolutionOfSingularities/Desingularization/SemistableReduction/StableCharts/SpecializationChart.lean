import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.AdjoinVariables
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def IsSpecializationMap (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) : Prop :=
  (∀ π₂ : chartSubring X.C₂ →+* Ω, (∀ b : chartSubring X.C₂, π₂ b = ((b : K) : Ω)) → ∀ (b : chartSubring X.C₁)
      (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) →
        ϑ f = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * (polynomialConstants Z j c i / Y.u)) b) ∧
    ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = parameterAndGaussVariables Z i → ϑ f = parameterAndGaussVariables Z i

def IsProductChart (Z : LaterGaussExtension Y) (A₂ : Subalgebra k Ω) (C₂' : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₂' : Subalgebra k Ω) : Prop :=
  IsAffineModel (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) A₂' ∧ (C₂'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂' ∧
    C₂'.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin k (Set.range (parameterAndGaussVariables Z))) ∧ (∀ i, C₂'.IsMonomial (X.C₂.x i)) ∧
    (∀ i, C₂'.IsMonomial (parameterAndGaussVariables Z i)) ∧ ((X.ν₂ : K) : Ω) / Y.u ∈ C₂'.R ∧ X.C₂.R ≤ C₂'.R

def ExistsProductChart : Prop := ∀ (Z : LaterGaussExtension Y), LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k → ∀ A₂ : Subalgebra k Ω, IsAffineModel (normValuation Ω) K A₂ →
  (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂ → ∃ C₂' A₂', IsProductChart Z A₂ C₂' A₂'

def ExistsSpecialization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k →
  ∀ c : Fin X.e → Polynomial k, ∃ ϑ, IsSpecializationMap Z j c ϑ

def MapMemLocalHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k →
  ∀ A₂ C₂' A₂', IsAffineModel (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂ → IsProductChart Z A₂ C₂' A₂' →
  ∀ c ϑ, IsSpecializationMap Z j c ϑ → ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ adjoinVars Z → ϑ f ∈ localHenselization (normValuation Ω) C₂'.R

def IsSpecializedChart (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (C₂' : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (A₂' : Subalgebra k Ω) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) : Prop :=
    (∀ f ∈ A₂', f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization (normValuation Ω) C'.R) ∧
    C'.HasMonomialDenominatorsOver (((adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map ϑ) ∧
    (∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1) ∧
    ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization (normValuation Ω) C'.R → ∀ P : Point Z,
      P ∈ D.disc (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = parameterAndGaussVariables Z i → P.2 i = π z

def ExistsSpecializationChart : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)), D.Lev = levelSet Z → D.Θ = actParameter Z true →
  D.Θi = actParameter Z false → D.Close = Close Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOfLaterIdentity Z → D.Gen = IsGenericParameter Z → D.b1 = SameUnitBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k → (∀ i, Z.R₁.IsMultipleOfFullMonomial (parameterAndGaussVariables Z i)) →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 →
  Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K) →
  ∀ A₂ C₂' A₂', IsAffineModel (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂ → IsProductChart Z A₂ C₂' A₂' →
  (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)) →
  (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (parameterAndGaussVariables Z) ∪ Set.range C₂'.x ∪ Z₁))) →
  ∃ c ϑ, IsSpecializationMap Z j c ϑ ∧ ∃ C', IsSpecializedChart Z D C₂' A₂' ϑ C'

end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
