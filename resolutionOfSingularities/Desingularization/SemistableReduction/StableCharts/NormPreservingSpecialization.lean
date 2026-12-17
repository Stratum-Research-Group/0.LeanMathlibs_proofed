import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.SpecializationChart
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

def ExistsSpecializationPreservingNorms : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k →
  ∀ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∃ c : Fin X.e → Polynomial k, ∀ ϑ, IsSpecializationMap Z j c ϑ → ∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖

def PointMapsTo (Z : LaterGaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (z : Ω) (w : Ω) : Prop :=
  ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = z ∧ ϑ f = w

def ExistsChartPushDown : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k →
  (∀ i, Z.R₁.IsMultipleOfFullMonomial (parameterAndGaussVariables Z i)) → Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K) → IsGaussTuple (normValuation Ω) K.val a 1 → ∀ A₂ C₂' A₂', IsAffineModel (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂ →
  IsProductChart Z A₂ C₂' A₂' → (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)) →
  (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (parameterAndGaussVariables Z) ∪ Set.range C₂'.x ∪ Z₁))) →
  ∃ (H₀ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
    (Z.R₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))) ∧
    ∀ c ϑ, IsSpecializationMap Z j c ϑ → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
      ∃ C' : MonomialChart (normValuation Ω) ϑ.fieldRange, (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) ∧
        (∃ hr : C'.r = Z.R₁.r, ∀ i, PointMapsTo Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) ∧
        (∀ f ∈ A₂', f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization (normValuation Ω) C'.R) ∧
        C'.HasMonomialDenominatorsOver (((adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map ϑ) ∧
        (∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
          ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1)

def UnitBallEqLocalHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)), D.Lev = levelSet Z → D.Θ = actParameter Z true →
  D.Θi = actParameter Z false → D.Close = Close Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOfLaterIdentity Z → D.Gen = IsGenericParameter Z → D.b1 = SameUnitBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k → (∀ i, Z.R₁.IsMultipleOfFullMonomial (parameterAndGaussVariables Z i)) →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 →
  ∀ H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
    (Z.R₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))) →
  ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ, IsSpecializationMap Z j c ϑ → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
    ∀ C' : MonomialChart (normValuation Ω) ϑ.fieldRange, (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) →
    (∃ hr : C'.r = Z.R₁.r, ∀ i, PointMapsTo Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) →
    (∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R) → (∀ i, parameterAndGaussVariables Z i ∈ localHenselization (normValuation Ω) C'.R) →
    (∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1) →
    (∀ i, ∃ e : Fin C'.r → ℤ, parameterAndGaussVariables Z i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖parameterAndGaussVariables Z i / ∏ l, C'.x l ^ e l‖ = 1) →
    ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization (normValuation Ω) C'.R → ∀ P : Point Z,
      P ∈ D.disc (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = parameterAndGaussVariables Z i → P.2 i = π z

end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
