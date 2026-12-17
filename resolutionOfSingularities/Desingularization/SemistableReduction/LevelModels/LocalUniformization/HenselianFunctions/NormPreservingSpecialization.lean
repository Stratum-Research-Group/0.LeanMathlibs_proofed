import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.Specializations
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

def ExistsNormPreservingSpecialization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k →
  ∀ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∃ c : Fin X.e → Polynomial k,
    (∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) ∧ (∀ i, c i ≠ 0 → ∃ n, ‖algebraMap k Ω ((c i).coeff n)‖ = 1) ∧
    ∀ ϑ, IsSpecialization Z j c ϑ → ∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖

def SpecializationTransports (Z : LaterGaussExtension Y) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (z : Ω) (w : Ω) : Prop :=
  ∃ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, Z.Qb f = z ∧ ϑ f = w

def ExistsChartAtCenterOfImage : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k →
  (∀ i, Z.R₁.IsGroundMaximalIdealMultiple (allVars Z i)) → IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → IsGaussTuple (normValuation Ω) K.val a 1 → ∀ A₂ C₂' A₂', IsAffineModel (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂ →
  IsProductChart Z A₂ C₂' A₂' → (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)) →
    (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) = C₂'.x0 → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)) →
  (∀ i, ∃ (γ : k) (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧ e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = algebraMap k Ω γ * e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (γ : k) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧
        z = algebraMap k Ω γ * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Set.range (allVars Z) ∪ insert C₂'.x0 (Set.range C₂'.x) ∪ Z₁))) →
  ∃ (H₀ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
    (Z.R₁.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) ∧
    ∀ c ϑ, IsSpecialization Z j c ϑ → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
      ∃ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, (C'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) ∧
        (∃ hr : C'.r = Z.R₁.r, ∀ i, SpecializationTransports Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) ∧
        (∀ f ∈ A₂', f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.x0 = algebraMap k Ω ϖ * g) ∧
        (∀ i, ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.x i = algebraMap k Ω ϖ * g) ∧
        (∀ j, ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.y j = algebraMap k Ω ϖ * g) ∧
        C'.HasMonomialDenominatorsOver (((adjoinVars Z).comap ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ϑ)) ∧
        (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
          ‖C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1)

def DomainEqUnitBallOfHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)), D.Lev = level Z → D.Θ = theta Z true →
  D.Θi = theta Z false → D.Close = AreClose Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOverGenericPoint Z → D.Gen = IsGenericParameter Z → D.b1 = SameUnitBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → (∀ i, Z.R₁.IsGroundMaximalIdealMultiple (allVars Z i)) →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStable Z.R₁ (Fin.append a Y.c) g) →
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 →
  ∀ H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b),
    (Z.R₁.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) →
  ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ c ϑ, IsSpecialization Z j c ϑ → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
    ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, (C'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) →
    (∃ hr : C'.r = Z.R₁.r, ∀ i, SpecializationTransports Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) →
    (∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R) → (∀ i, allVars Z i ∈ localHenselization (normValuation Ω) C'.R) →
    (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) →
    (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) →
    ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), (S : Set Ω) = localHenselization (normValuation Ω) C'.R → ∀ P : ChartPoint Z,
      P ∈ D.domain (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allVars Z i → P.2 i = π z

end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
