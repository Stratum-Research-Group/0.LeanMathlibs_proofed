import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.DynamicsBallAndTransport
import Desingularization.HenselianFunctions.TranslationDisc
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def DynamicsHypotheses (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) : Prop :=
  D.Lev = levelSet Z ∧ D.Θ = thetaMap Z true ∧ D.Θi = thetaMap Z false ∧ D.Close = IsClose Z ∧ D.E0 = IsConjugateOfIdentity Z ∧ D.E1 = IsConjugateOverChartPoint Z ∧
  D.Gen = IsGenericParam Z ∧ D.b1 = SameChartBall Z ∧ (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) ∧
  (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) ∧ IsLargeHahnField k Ω ∧ CompleteSpace Ω ∧ IsAlgClosed Ω ∧ Desingularization.LogResolution.IsPerfectPrimeField k ∧
  (∀ i, Z.R₁.IsMultipleOfFullMonomial (allGaussVars Z i)) ∧
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 ∧ IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 ∧
  (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)))

def IsGoodSpecialization (Z : GaussExtension Y) (j : Fin Z.m) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω) : Prop :=
  IsSpecialisationAt Z j c ϑ ∧ ((C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) ∧ Desingularization.LogResolution.PushedBall.IsLinkedThickChart κg ϑ C') ∧
  (∃ hr : C'.r = Z.R₁.r, ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) ∧
  (∀ f ∈ X.C₂.R, f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧ (∀ i, allGaussVars Z i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧
  (∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
    ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1) ∧
  (∀ i, ∃ e : Fin C'.r → ℤ, allGaussVars Z i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
    ‖allGaussVars Z i / ∏ l, C'.x l ^ e l‖ = 1) ∧ (S : Set Ω) = localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R

def ballPoints (Z : GaussExtension Y) {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) : Set (Point Z) :=
  {P | ∃ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧ (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
    (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = π z}

def specializedParameter (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (Q : Point Z) : Fin X.e → Ω :=
  fun i => Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) / Q.2 0

def baseParameter (Y : PushedValuationWithFamilies X) : Fin X.e → Ω := Y.s' / fun _ => Y.u

def EventuallyAtGoodSpecializations (Z : GaussExtension Y) (j : Fin Z.m) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (Φ : ∀ (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω), ValuationChart (normValuation Ω) ϑ.fieldRange → Subalgebra k Ω → Prop) :
    Prop :=
  ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ C' S, IsGoodSpecialization Z j H₀ c ϑ C' S → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) → Φ c ϑ C' S

def BallPointsInLevel : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun c _ C' S => ∀ Q ∈ ballPoints Z C' S, Q ∈ D.Lev 6 ∧ D.Θ (specializedParameter Z j c Q) Q ∈ D.Lev 6

def VarsMoveLessOnBallPoints : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun _ _ C' S => ∀ Q ∈ ballPoints Z C' S, ∀ i, ‖Q.2 i - allGaussVars Z i‖ < ‖allGaussVars Z i‖

def UnitMovesLessOnBalls : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → ∀ s Q, D.Gen (identityPoint Z) s → D.b1 (D.Θ s (identityPoint Z)) Q → ∀ i, ‖Q.2 i - allGaussVars Z i‖ < ‖allGaussVars Z i‖

def MapsBallInto : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun c _ C' S => ∀ Q ∈ ballPoints Z C' S,
    D.b1 (D.Θ (baseParameter Y - specializedParameter Z j c (identityPoint Z)) (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z)))
      (D.Θ (baseParameter Y - specializedParameter Z j c (identityPoint Z)) (D.Θ (specializedParameter Z j c Q) Q))

def MapsBallOnto : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun c _ C' S => ∀ Q'',
    D.b1 (D.Θ (baseParameter Y - specializedParameter Z j c (identityPoint Z)) (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z))) Q'' →
    ∃ Q ∈ ballPoints Z C' S, D.Θ (baseParameter Y - specializedParameter Z j c (identityPoint Z)) (D.Θ (specializedParameter Z j c Q) Q) = Q''

end
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
