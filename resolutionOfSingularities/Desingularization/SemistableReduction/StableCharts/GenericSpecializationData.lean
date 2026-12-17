import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.NormPreservingSpecialization
import Desingularization.SemistableReduction.StableCharts.StableToricRefinementOfStabilityCriteria
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def StandingHypotheses (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) : Prop :=
  D.Lev = levelSet Z ∧ D.Θ = actParameter Z true ∧ D.Θi = actParameter Z false ∧ D.Close = Close Z ∧ D.E0 = IsConjugateOfIdentity Z ∧ D.E1 = IsConjugateOfLaterIdentity Z ∧
  D.Gen = IsGenericParameter Z ∧ D.b1 = SameUnitBall Z ∧ (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) ∧
  (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) ∧ LargeField k Ω ∧ CompleteSpace Ω ∧ IsAlgClosed Ω ∧ Desingularization.PerfectBaseField k ∧
  (∀ i, Z.R₁.IsMultipleOfFullMonomial (parameterAndGaussVariables Z i)) ∧
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 ∧ IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 ∧
  (Z.R₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _)))

def IsSpecializationData (Z : LaterGaussExtension Y) (j : Fin Z.m) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω) : Prop :=
  IsSpecializationMap Z j c ϑ ∧ (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) ∧
  (∃ hr : C'.r = Z.R₁.r, ∀ i, PointMapsTo Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) ∧
  (∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∀ i, parameterAndGaussVariables Z i ∈ localHenselization (normValuation Ω) C'.R) ∧
  (∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
    ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1) ∧
  (∀ i, ∃ e : Fin C'.r → ℤ, parameterAndGaussVariables Z i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
    ‖parameterAndGaussVariables Z i / ∏ l, C'.x l ^ e l‖ = 1) ∧ (S : Set Ω) = localHenselization (normValuation Ω) C'.R

def ballPoints (Z : LaterGaussExtension Y) {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) : Set (Point Z) :=
  {P | ∃ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S C'.x π ∧ (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
    (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = parameterAndGaussVariables Z i → P.2 i = π z}

def specializedParam (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (Q : Point Z) : Fin X.e → Ω :=
  fun i => Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) / Q.2 0

def baseParam (Y : PushedValuation X) : Fin X.e → Ω := Y.s' / fun _ => Y.u

def IsTrueForGenericSpecialization (Z : LaterGaussExtension Y) (j : Fin Z.m) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (Φ : ∀ (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω), MonomialChart (normValuation Ω) ϑ.fieldRange → Subalgebra k Ω → Prop) :
    Prop :=
  ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ C' S, IsSpecializationData Z j H₀ c ϑ C' S → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) → Φ c ϑ C' S

def BallPointsInLevelSix : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun c _ C' S => ∀ Q ∈ ballPoints Z C' S, Q ∈ D.Lev 6 ∧ D.Θ (specializedParam Z j c Q) Q ∈ D.Lev 6

def VarsCloseOnReadBall : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun _ _ C' S => ∀ Q ∈ ballPoints Z C' S, ∀ i, ‖Q.2 i - parameterAndGaussVariables Z i‖ < ‖parameterAndGaussVariables Z i‖

def VarsCloseOnGenericBall : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → ∀ s Q, D.Gen (identityPoint Z) s → D.b1 (D.Θ s (identityPoint Z)) Q → ∀ i, ‖Q.2 i - parameterAndGaussVariables Z i‖ < ‖parameterAndGaussVariables Z i‖

def GenericShiftMapsInto : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun c _ C' S => ∀ Q ∈ ballPoints Z C' S,
    D.b1 (D.Θ (baseParam Y - specializedParam Z j c (identityPoint Z)) (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)))
      (D.Θ (baseParam Y - specializedParam Z j c (identityPoint Z)) (D.Θ (specializedParam Z j c Q) Q))

def GenericShiftMapsOnto : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun c _ C' S => ∀ Q'',
    D.b1 (D.Θ (baseParam Y - specializedParam Z j c (identityPoint Z)) (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z))) Q'' →
    ∃ Q ∈ ballPoints Z C' S, D.Θ (baseParam Y - specializedParam Z j c (identityPoint Z)) (D.Θ (specializedParam Z j c Q) Q) = Q''

end
end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
