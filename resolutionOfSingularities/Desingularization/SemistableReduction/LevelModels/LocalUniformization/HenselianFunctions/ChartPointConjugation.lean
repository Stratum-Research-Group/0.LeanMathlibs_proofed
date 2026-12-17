import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaterChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaDynamics
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics

def ExistsProductChartOfGaussTuple (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), IsAffineModel (normValuation Ω) K A →
  (C.R : Set Ω) = localizationAtCenter (normValuation Ω) A → ∀ (m : ℕ) (z : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, 0 < r i ∧ r i < 1) →
  IsGaussTuple (normValuation Ω) K.val z r →
  ∃ (C' : ValuationChart (normValuation Ω) (adjoinParams K z)) (A' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), IsAffineModel (normValuation Ω) (adjoinParams K z) A' ∧ (C'.R : Set Ω) = localizationAtCenter (normValuation Ω) A' ∧
    A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range z) ≤ A' ∧ C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range z)) ∧
    C.R ≤ C'.R ∧ (∀ i, C'.IsMonomial (C.x i)) ∧ (∀ i, C'.IsMonomial (z i)) ∧
    ∀ f ∈ C'.R, ∃ g ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range z), ∃ h ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range z),
      C'.IsMonomial h ∧ f = g / h

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

abbrev ChartPoint (Z : LaterGaussExtension Y) := (productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) × (Fin (Z.m + 1) → Ω)

def allVars (Z : LaterGaussExtension Y) : Fin (Z.m + 1) → Ω := Fin.cons Y.u Z.b

def level (Z : LaterGaussExtension Y) (l : ℕ) : Set (ChartPoint Z) :=
  {P | P.1 ∈ X.Lev l ∧ ∀ i, ‖P.2 i‖ = ‖allVars Z i‖}

def theta (Z : LaterGaussExtension Y) (b : Bool) (s : Fin X.e → Ω) (P : ChartPoint Z) : ChartPoint Z := (X.mΘ b s P.1, P.2)

def AreClose (Z : LaterGaussExtension Y) (P P' : ChartPoint Z) : Prop := X.Close P.1 P'.1 ∧ P.2 = P'.2

def IsConjugateOfIdentity (Z : LaterGaussExtension Y) (P : ChartPoint Z) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ i, j (a i) = a i) ∧ (∀ f : productChartRing X.C₁ a, P.1 f = j f) ∧
    ∀ i, P.2 i = j (allVars Z i)

def IsGenericParameter (Z : LaterGaussExtension Y) (P : ChartPoint Z) (s : Fin X.e → Ω) : Prop :=
  ‖P.2 0‖ = ‖Y.u‖ ∧ (∀ i, ‖s i * P.2 0‖ ≤ 1) ∧ ∀ (q : MvPolynomial (Fin X.e) (MvPolynomial (Fin (Z.m + 1)) (productChartRing X.C₁ a))) d,
    ‖eval₂ (P.1 : productChartRing X.C₁ a →+* Ω) P.2 (q.coeff d)‖ ≤
      ‖eval₂ (eval₂Hom (P.1 : productChartRing X.C₁ a →+* Ω) P.2) (fun i => s i * P.2 0) q‖

def LiesOver (Z : LaterGaussExtension Y) (π : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (P : ChartPoint Z) : Prop :=
  Z.LiesUnder π P.1 ∧ ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = allVars Z i → π f = P.2 i

def IsConjugateOverGenericPoint (Z : LaterGaussExtension Y) (P : ChartPoint Z) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ i, j (a i) = a i) ∧
    LiesOver Z ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (productChartRing Z.R₁ a).val) P

def SameUnitBall (Z : LaterGaussExtension Y) (P P' : ChartPoint Z) : Prop :=
  P = P' ∨ ∃ π π', IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π ∧ LiesOver Z π P ∧ LiesOver Z π' P' ∧ InSameUnitBall Z.R₁.x π π'

def GaussTuplesOfGaussBase : Prop := ∀ (Z : LaterGaussExtension Y), IsGaussTuple (normValuation Ω) K.val a 1 →
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1 ∧ IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 ∧
  IsGaussTuple (normValuation Ω) (adjoinParams Z.Qb.fieldRange a).val Y.c 1 ∧
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams (adjoinParams K a) ![Y.u]) Z.b).val Y.s' 1 ∧
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 ∧ IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 ∧
  IsGaussTuple (normValuation Ω) K.val (allVars Z) (Fin.cons Y.ru Z.r)

def ExtensionsCompatible : Prop := IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k →
  ∀ (π : chartSubring X.C₄ →+* Ω), IsAdmissiblePoint (Ideal.span {f : chartSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) π →
  ∀ (π₂ : chartSubring X.C₂ →+* Ω), (∀ (b : chartSubring X.C₂) (b' : chartSubring X.C₄), (b : K) = b' → π₂ b = π b') →
  ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ i, ‖π X.ν₄ * s i‖ ≤ 1) → ∀ (b : chartSubring X.C₁) (b₃ : chartSubring X.C₃), (b : K) = b₃ →
    X.T₂ true (evalPoint π₂ fun i => π₂ X.ν₂ * s i) b = X.T₄ (evalPoint π fun i => π X.ν₄ * s i) b₃

def InverseAfterExtensionEq : Prop := IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) →
  IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ (π : chartSubring X.C₄ →+* Ω), IsAdmissiblePoint (Ideal.span {f : chartSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) π →
  ∀ s : Fin X.e → Ω, (∀ i, ‖π X.ν₄ * s i‖ ≤ 1) →
  ∀ (b : chartSubring X.C₂) (b' : chartSubring X.C₄), (b : K) = b' →
    X.T₃ false (evalPoint (X.T₄ (evalPoint π fun i => π X.ν₄ * s i)) fun i => X.T₄ (evalPoint π fun i => π X.ν₄ * s i) X.ν₃ * s i) b =
      π b'

def ExistsDynamics : Prop := ∀ (Z : LaterGaussExtension Y), IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → Z.HasBallProperty →
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStable Z.R₁ (Fin.append a Y.c) g) →
  ∃ D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω), D.Lev = level Z ∧ D.Θ = theta Z true ∧ D.Θi = theta Z false ∧ D.Close = AreClose Z ∧
    D.E0 = IsConjugateOfIdentity Z ∧ D.E1 = IsConjugateOverGenericPoint Z ∧ D.Gen = IsGenericParameter Z ∧ D.b1 = SameUnitBall Z ∧
    (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) ∧ (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1)

def identityPoint (Z : LaterGaussExtension Y) : ChartPoint Z := ((productChartRing X.C₁ a).val, allVars Z)

noncomputable def evalConstantsAtRatio (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) : Fin X.e → Ω :=
  fun i => Polynomial.aeval (Z.b j / Y.u) (c i)

def ExistsSpecializationWithCharts : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)), D.Lev = level Z → D.Θ = theta Z true →
  D.Θi = theta Z false → D.Close = AreClose Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOverGenericPoint Z → D.Gen = IsGenericParameter Z → D.b1 = SameUnitBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → (∀ i, Z.R₁.IsGroundMaximalIdealMultiple (allVars Z i)) →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStable Z.R₁ (Fin.append a Y.c) g) →
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 →
  IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) →
  ∀ A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) K A₂ →
  (X.C₂.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂ →
  ∀ (C₂' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₂' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω),
    IsAffineModel (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b) A₂' → (C₂'.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂' →
    C₂'.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z))) → X.C₂.R ≤ C₂'.R →
    (∀ i, C₂'.IsMonomial (X.C₂.x i)) → (∀ i, C₂'.IsMonomial (allVars Z i)) → ((X.ν₂ : K) : Ω) / Y.u ∈ C₂'.R →
    (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)) →
    (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) = C₂'.x0 → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)) →
    (∀ i, ∃ (γ : k) (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧ e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = algebraMap k Ω γ * e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (γ : k) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧
        z = algebraMap k Ω γ * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Set.range (allVars Z) ∪ insert C₂'.x0 (Set.range C₂'.x) ∪ Z₁))) →
  ∃ (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (A₁' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange),
    (∃ c : Fin X.e → Polynomial k, (∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) ∧ (∀ i, c i ≠ 0 → ∃ n, ‖algebraMap k Ω ((c i).coeff n)‖ = 1) ∧
      ∀ π₂ : chartSubring X.C₂ →+* Ω, (∀ b : chartSubring X.C₂, π₂ b = ((b : K) : Ω)) → ∀ (b : chartSubring X.C₁)
      (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) →
        ϑ f = X.T₂ true (evalPoint π₂ fun i => π₂ X.ν₂ * (evalConstantsAtRatio Z j c i / Y.u)) b) ∧
    (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = allVars Z i → ϑ f = allVars Z i) ∧
    IsAffineModel (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b) A₁' ∧
    (X.C₁.R : Set Ω) ⊆ localizationAtCenter (normValuation Ω) A₁' ∧ (∀ i, allVars Z i ∈ A₁') ∧
    (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ A₁' → ϑ f ∈ localHenselization (normValuation Ω) C₂'.R) ∧
    (∀ f ∈ A₂', f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.x0 = algebraMap k Ω ϖ * g) ∧
    (∀ i, ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.x i = algebraMap k Ω ϖ * g) ∧
    (∀ j, ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.y j = algebraMap k Ω ϖ * g) ∧
    C'.HasMonomialDenominatorsOver ((A₁'.comap ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ϑ)) ∧
    (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) ∧
    ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), (S : Set Ω) = localHenselization (normValuation Ω) C'.R → ∀ P : ChartPoint Z,
      P ∈ D.domain (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allVars Z i → P.2 i = π z

def DomainEqUnitBall (Z : LaterGaussExtension Y) (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) : Prop :=
  ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), (S : Set Ω) = localHenselization (normValuation Ω) R₀.R → ∀ P : ChartPoint Z,
    P ∈ D.domain (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsInUnitBall (normValuation Ω) S R₀.x π ∧
      (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allVars Z i → P.2 i = π z

def ExistsStableToricRefinement : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)), D.Lev = level Z → D.Θ = theta Z true →
  D.Θi = theta Z false → D.Close = AreClose Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOverGenericPoint Z → D.Gen = IsGenericParameter Z → D.b1 = SameUnitBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1 →
  p.Prime → CharP k p → ∀ (J : Set (Fin n)),
  (∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    IsStable Z.R₁ (Fin.append a Y.c) g) →
  (∀ g, IsNormPreservingTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g → IsStable Z.R₁ a g) →
  ∀ (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), DomainEqUnitBall Z D R₀ →
  R₀.HasMonomialDenominatorsOver A₀ → A₀ ≤ X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z)) →
  (∀ i, R₀.IsMonomial (X.C₂.x i)) → (X.C₂.R : Set Ω) ⊆ R₀.R →
  ∃ R₀' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b), IsToricRefinement R₀ R₀' ∧ ∀ R₀'', (R₀'' = R₀' ∨ IsToricRefinement R₀' R₀'') →
    (∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinParams K a, g f = (FF t).g f) → g Y.u = Y.u →
      (∀ i, g (Z.b i) = Z.b i) → IsStable R₀'' a g) ∧
    ∀ g, IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → IsStable R₀'' a g

end
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
