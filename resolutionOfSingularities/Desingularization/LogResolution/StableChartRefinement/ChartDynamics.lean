import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
import Desingularization.HenselianFunctions.TranslationDynamics
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

abbrev Point (Z : GaussExtension Y) := (centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) × (Fin (Z.m + 1) → Ω)

def allGaussVars (Z : GaussExtension Y) : Fin (Z.m + 1) → Ω := Fin.cons Y.u Z.b

def levelSet (Z : GaussExtension Y) (l : ℕ) : Set (Point Z) :=
  {P | P.1 ∈ X.Lev l ∧ ∀ i, ‖P.2 i‖ = ‖allGaussVars Z i‖}

def thetaMap (Z : GaussExtension Y) (b : Bool) (s : Fin X.e → Ω) (P : Point Z) : Point Z := (X.mΘ b s P.1, P.2)

def IsClose (Z : GaussExtension Y) (P P' : Point Z) : Prop := X.Close P.1 P'.1 ∧ P.2 = P'.2

def IsConjugateOfIdentity (Z : GaussExtension Y) (P : Point Z) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ i, j (a i) = a i) ∧ (∀ f : centerSubalgebraSupAdjoin X.C₁ a, P.1 f = j f) ∧
    ∀ i, P.2 i = j (allGaussVars Z i)

def IsGenericParam (Z : GaussExtension Y) (P : Point Z) (s : Fin X.e → Ω) : Prop :=
  ‖P.2 0‖ = ‖Y.u‖ ∧ (∀ i, ‖s i * P.2 0‖ ≤ 1) ∧ ∀ (q : MvPolynomial (Fin X.e) (MvPolynomial (Fin (Z.m + 1)) (centerSubalgebraSupAdjoin X.C₁ a))) d,
    ‖eval₂ (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2 (q.coeff d)‖ ≤
      ‖eval₂ (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2) (fun i => s i * P.2 0) q‖

def LiesOver (Z : GaussExtension Y) (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (P : Point Z) : Prop :=
  Z.LiesUnder π P.1 ∧ ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = allGaussVars Z i → π f = P.2 i

def IsConjugateOverChartPoint (Z : GaussExtension Y) (P : Point Z) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ i, j (a i) = a i) ∧
    LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) P

def SameChartBall (Z : GaussExtension Y) (P P' : Point Z) : Prop :=
  P = P' ∨ ∃ π π', IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π ∧ LiesOver Z π P ∧ LiesOver Z π' P' ∧ IsInUnitBallOf Z.R₁.x π π'

def GaussTuplesOfAdjunctions : Prop := ∀ (Z : GaussExtension Y), IsGaussTuple (normValuation Ω) K.val a 1 →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 ∧ IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple Z.Qb.fieldRange a).val Y.c 1 ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b).val Y.s' 1 ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 ∧ IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 ∧
  IsGaussTuple (normValuation Ω) K.val (allGaussVars Z) (Fin.cons Y.ru Z.r)

def ThetaExtensionsCompatible : Prop := IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k →
  ∀ (π : centerSubring X.C₄ →+* Ω), Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : centerSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) π →
  ∀ (π₂ : centerSubring X.C₂ →+* Ω), (∀ (b : centerSubring X.C₂) (b' : centerSubring X.C₄), (b : K) = b' → π₂ b = π b') →
  ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ i, ‖π X.ν₄ * s i‖ ≤ 1) → ∀ (b : centerSubring X.C₁) (b₃ : centerSubring X.C₃), (b : K) = b₃ →
    X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * s i) b = X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i) b₃

def ThetaInverseExtensionComp : Prop := IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → IsValuedFunctionFieldOverGround κg K →
  IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ (π : centerSubring X.C₄ →+* Ω), Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : centerSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) π →
  ∀ s : Fin X.e → Ω, (∀ i, ‖π X.ν₄ * s i‖ ≤ 1) →
  ∀ (b : centerSubring X.C₂) (b' : centerSubring X.C₄), (b : K) = b' →
    X.T₃ false (Desingularization.HenselianFunctions.evalPoint (X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i)) fun i => X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i) X.ν₃ * s i) b =
      π b'

def DynamicsExists : Prop := ∀ (Z : GaussExtension Y), IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → Z.LiftsCloseMoves →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) →
  ∃ D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω), D.Lev = levelSet Z ∧ D.Θ = thetaMap Z true ∧ D.Θi = thetaMap Z false ∧ D.Close = IsClose Z ∧
    D.E0 = IsConjugateOfIdentity Z ∧ D.E1 = IsConjugateOverChartPoint Z ∧ D.Gen = IsGenericParam Z ∧ D.b1 = SameChartBall Z ∧
    (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) ∧ (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1)

def identityPoint (Z : GaussExtension Y) : Point Z := ((centerSubalgebraSupAdjoin X.C₁ a).val, allGaussVars Z)

noncomputable def constantsAtRatio (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) : Fin X.e → Ω :=
  fun i => Polynomial.aeval (Z.b j / Y.u) (c i)

def SpecialisationWithChartsExists : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)), D.Lev = levelSet Z → D.Θ = thetaMap Z true →
  D.Θi = thetaMap Z false → D.Close = IsClose Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOverChartPoint Z → D.Gen = IsGenericParam Z → D.b1 = SameChartBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → (∀ i, Z.R₁.IsMultipleOfFullMonomial (allGaussVars Z i)) →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 →
  IsValuedFunctionFieldOverGround κg K →
  ∀ A₂ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) K A₂ →
  (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ →
  ∀ (C₂' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₂' : Subalgebra k Ω),
    IsAffineModel κg (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) A₂' → (C₂'.R : Set Ω) = centerLocalization (normValuation Ω) A₂' →
    C₂'.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) → X.C₂.R ≤ C₂'.R →
    (∀ i, C₂'.IsMonomial (X.C₂.x i)) → (∀ i, C₂'.IsMonomial (allGaussVars Z i)) → ((X.ν₂ : K) : Ω) / Y.u ∈ C₂'.R →
    (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)) →
    (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (allGaussVars Z) ∪ Set.range C₂'.x ∪ Z₁))) →
  ∃ (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (A₁' : Subalgebra k Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange),
    (∃ c : Fin X.e → Polynomial k, ∀ π₂ : centerSubring X.C₂ →+* Ω, (∀ b : centerSubring X.C₂, π₂ b = ((b : K) : Ω)) → ∀ (b : centerSubring X.C₁)
      (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) →
        ϑ f = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * (constantsAtRatio Z j c i / Y.u)) b) ∧
    (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = allGaussVars Z i → ϑ f = allGaussVars Z i) ∧
    IsAffineModel κg (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) A₁' ∧
    (X.C₁.R : Set Ω) ⊆ centerLocalization (normValuation Ω) A₁' ∧ (∀ i, allGaussVars Z i ∈ A₁') ∧ IsLinkedThickChart κg ϑ C' ∧
    (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ A₁' → ϑ f ∈ localHenselization κg (normValuation Ω) C₂'.R) ∧
    (∀ f ∈ A₂', f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧
    C'.HasMonomialDenominators ((A₁'.comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map ϑ) ∧
    (∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1) ∧
    ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R → ∀ P : Point Z,
      P ∈ D.disc (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = π z

def IsUnitBallOfDynamics (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) : Prop :=
  R₀.IsCenterOfFiniteType κg ∧ ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization κg (normValuation Ω) R₀.R → ∀ P : Point Z,
    P ∈ D.disc (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S R₀.x π ∧
      (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = π z

def StableToricRefinementExists : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)), D.Lev = levelSet Z → D.Θ = thetaMap Z true →
  D.Θi = thetaMap Z false → D.Close = IsClose Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOverChartPoint Z → D.Gen = IsGenericParam Z → D.b1 = SameChartBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 →
  p.Prime → CharP k p → ∀ (J : Set (Fin n)),
  (∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) →
  (∀ g, IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g → MapsCenterToHenselization Y.pushedGround Z.R₁ a g) →
  ∀ (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), IsUnitBallOfDynamics Z D R₀ →
  R₀.HasMonomialDenominators A₀ → A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (allGaussVars Z)) →
  (∀ i, R₀.IsMonomial (X.C₂.x i)) → (X.C₂.R : Set Ω) ⊆ R₀.R →
  ∃ R₀' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), IsToricRefinement R₀ R₀' ∧ ∀ R₀'', (R₀'' = R₀' ∨ IsToricRefinement R₀' R₀'') →
    (∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → g Y.u = Y.u →
      (∀ i, g (Z.b i) = Z.b i) → MapsCenterToHenselization κg R₀'' a g) ∧
    ∀ g, IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → MapsCenterToHenselization κg R₀'' a g

end
end ChartDynamics
end Desingularization.LogResolution.PushedBall
