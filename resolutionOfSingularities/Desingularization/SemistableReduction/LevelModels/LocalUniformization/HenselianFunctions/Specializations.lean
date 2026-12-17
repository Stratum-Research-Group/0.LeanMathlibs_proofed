import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinedVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def IsSpecialization (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) : Prop :=
  (∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) ∧ (∀ i, c i ≠ 0 → ∃ n, ‖algebraMap k Ω ((c i).coeff n)‖ = 1) ∧
  (∀ π₂ : chartSubring X.C₂ →+* Ω, (∀ b : chartSubring X.C₂, π₂ b = ((b : K) : Ω)) → ∀ (b : chartSubring X.C₁)
      (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) →
        ϑ f = X.T₂ true (evalPoint π₂ fun i => π₂ X.ν₂ * (evalConstantsAtRatio Z j c i / Y.u)) b) ∧
    ∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = allVars Z i → ϑ f = allVars Z i

def IsProductChart (Z : LaterGaussExtension Y) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (C₂' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₂' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Prop :=
  IsAffineModel (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b) A₂' ∧ (C₂'.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂' ∧
    C₂'.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z))) ∧ (∀ i, C₂'.IsMonomial (X.C₂.x i)) ∧
    (∀ i, C₂'.IsMonomial (allVars Z i)) ∧ ((X.ν₂ : K) : Ω) / Y.u ∈ C₂'.R ∧ X.C₂.R ≤ C₂'.R

def ExistsProductChart : Prop := ∀ (Z : LaterGaussExtension Y), IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → ∀ A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) K A₂ →
  (X.C₂.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂ → ∃ C₂' A₂', IsProductChart Z A₂ C₂' A₂'

def ExistsSpecialization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k →
  ∀ c : Fin X.e → Polynomial k, (∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) →
    (∀ i, c i ≠ 0 → ∃ n, ‖algebraMap k Ω ((c i).coeff n)‖ = 1) → ∃ ϑ, IsSpecialization Z j c ϑ

def SpecializationMemHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k →
  ∀ A₂ C₂' A₂', IsAffineModel (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂ → IsProductChart Z A₂ C₂' A₂' →
  ∀ c ϑ, IsSpecialization Z j c ϑ → ∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ adjoinVars Z → ϑ f ∈ localHenselization (normValuation Ω) C₂'.R

def IsSpecializedChart (Z : LaterGaussExtension Y) (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (C₂' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b))
    (A₂' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) : Prop :=
    (∀ f ∈ A₂', f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.x0 = algebraMap k Ω ϖ * g) ∧
    (∀ i, ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.x i = algebraMap k Ω ϖ * g) ∧
    (∀ j, ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.y j = algebraMap k Ω ϖ * g) ∧
    C'.HasMonomialDenominatorsOver (((adjoinVars Z).comap ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ϑ)) ∧
    (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) ∧
    ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), (S : Set Ω) = localHenselization (normValuation Ω) C'.R → ∀ P : ChartPoint Z,
      P ∈ D.domain (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allVars Z i → P.2 i = π z

def ExistsSpecializedChart : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)), D.Lev = level Z → D.Θ = theta Z true →
  D.Θi = theta Z false → D.Close = AreClose Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOverGenericPoint Z → D.Gen = IsGenericParameter Z → D.b1 = SameUnitBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → (∀ i, Z.R₁.IsGroundMaximalIdealMultiple (allVars Z i)) →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStable Z.R₁ (Fin.append a Y.c) g) →
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 →
  IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) →
  ∀ A₂ C₂' A₂', IsAffineModel (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂ → IsProductChart Z A₂ C₂' A₂' →
  (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)) →
    (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) = C₂'.x0 → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)) →
  (∀ i, ∃ (γ : k) (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧ e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = algebraMap k Ω γ * e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (γ : k) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧
        z = algebraMap k Ω γ * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Set.range (allVars Z) ∪ insert C₂'.x0 (Set.range C₂'.x) ∪ Z₁))) →
  ∃ c ϑ, IsSpecialization Z j c ϑ ∧ ∃ C', IsSpecializedChart Z D C₂' A₂' ϑ C'

end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
