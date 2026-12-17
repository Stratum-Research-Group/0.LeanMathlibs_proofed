import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormPreservingSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableToricRefinementOfProductChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def DynamicsHypotheses (Z : LaterGaussExtension Y) (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)) : Prop :=
  D.Lev = level Z ∧ D.Θ = theta Z true ∧ D.Θi = theta Z false ∧ D.Close = AreClose Z ∧ D.E0 = IsConjugateOfIdentity Z ∧ D.E1 = IsConjugateOverGenericPoint Z ∧
  D.Gen = IsGenericParameter Z ∧ D.b1 = SameUnitBall Z ∧ (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) ∧
  (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) ∧ IsLargeExtension k Ω ∧ CompleteSpace Ω ∧ IsAlgClosed Ω ∧ Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k ∧
  (∀ i, Z.R₁.IsGroundMaximalIdealMultiple (allVars Z i)) ∧
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStable Z.R₁ (Fin.append a Y.c) g) ∧
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 ∧ IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 ∧
  (Z.R₁.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _)))

def IsSpecializationData (Z : LaterGaussExtension Y) (j : Fin Z.m) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Prop :=
  IsSpecialization Z j c ϑ ∧ (C'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) ∧
  (∃ hr : C'.r = Z.R₁.r, ∀ i, SpecializationTransports Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) ∧
  (∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∀ i, allVars Z i ∈ localHenselization (normValuation Ω) C'.R) ∧
  (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
    ‖X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) ∧
  (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
    ‖allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) ∧ (S : Set Ω) = localHenselization (normValuation Ω) C'.R

def ballPoints (Z : LaterGaussExtension Y) {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Set (ChartPoint Z) :=
  {P | ∃ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧ (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
    (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allVars Z i → P.2 i = π z}

def specializedParam (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (Q : ChartPoint Z) : Fin X.e → Ω :=
  fun i => Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) / Q.2 0

def baseParam (Y : PushedValuationData X) : Fin X.e → Ω := Y.s' / fun _ => Y.u

def EventuallyForSpecializations (Z : LaterGaussExtension Y) (j : Fin Z.m) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b))
    (Φ : ∀ (c : Fin X.e → Polynomial k) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω), ValuationChart (normValuation Ω) ϑ.fieldRange → Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω → Prop) :
    Prop :=
  ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ c ϑ C' S, IsSpecializationData Z j H₀ c ϑ C' S → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) → Φ c ϑ C' S

def BallPointsInLevelSix : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun c _ C' S => ∀ Q ∈ ballPoints Z C' S, Q ∈ D.Lev 6 ∧ D.Θ (specializedParam Z j c Q) Q ∈ D.Lev 6

def VarsCloseOnSpecializationBalls : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun _ _ C' S => ∀ Q ∈ ballPoints Z C' S, ∀ i, ‖Q.2 i - allVars Z i‖ < ‖allVars Z i‖

def VarsCloseOnGenericBalls : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → ∀ s Q, D.Gen (identityPoint Z) s → D.b1 (D.Θ s (identityPoint Z)) Q → ∀ i, ‖Q.2 i - allVars Z i‖ < ‖allVars Z i‖

def PushMapsBallInto : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun c _ C' S => ∀ Q ∈ ballPoints Z C' S,
    D.b1 (D.Θ (baseParam Y - specializedParam Z j c (identityPoint Z)) (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)))
      (D.Θ (baseParam Y - specializedParam Z j c (identityPoint Z)) (D.Θ (specializedParam Z j c Q) Q))

def PushMapsBallOnto : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun c _ C' S => ∀ Q'',
    D.b1 (D.Θ (baseParam Y - specializedParam Z j c (identityPoint Z)) (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z))) Q'' →
    ∃ Q ∈ ballPoints Z C' S, D.Θ (baseParam Y - specializedParam Z j c (identityPoint Z)) (D.Θ (specializedParam Z j c Q) Q) = Q''

end
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
