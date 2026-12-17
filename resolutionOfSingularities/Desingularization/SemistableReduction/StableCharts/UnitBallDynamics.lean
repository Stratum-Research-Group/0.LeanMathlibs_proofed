import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.DescentCharts
import Desingularization.HenselianFunctions.TranslationDynamics
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions

def ExistsProductChartGauss (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart (normValuation Ω) K) (A : Subalgebra k Ω), IsAffineModel (normValuation Ω) K A →
  (C.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A → ∀ (m : ℕ) (z : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, 0 < r i ∧ r i < 1) →
  IsGaussTuple (normValuation Ω) K.val z r →
  ∃ (C' : MonomialChart (normValuation Ω) (adjoinTuple K z)) (A' : Subalgebra k Ω), IsAffineModel (normValuation Ω) (adjoinTuple K z) A' ∧ (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A' ∧
    A ⊔ Algebra.adjoin k (Set.range z) ≤ A' ∧ C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k (Set.range z)) ∧
    C.R ≤ C'.R ∧ (∀ i, C'.IsMonomial (C.x i)) ∧ (∀ i, C'.IsMonomial (z i)) ∧
    ∀ f ∈ C'.R, ∃ g ∈ C.R ⊔ Algebra.adjoin k (Set.range z), ∃ h ∈ C.R ⊔ Algebra.adjoin k (Set.range z),
      C'.IsMonomial h ∧ f = g / h
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

abbrev Point (Z : LaterGaussExtension Y) := (productChartRing X.C₁ a →ₐ[k] Ω) × (Fin (Z.m + 1) → Ω)

def parameterAndGaussVariables (Z : LaterGaussExtension Y) : Fin (Z.m + 1) → Ω := Fin.cons Y.u Z.b

def levelSet (Z : LaterGaussExtension Y) (l : ℕ) : Set (Point Z) :=
  {P | P.1 ∈ X.Lev l ∧ ∀ i, ‖P.2 i‖ = ‖parameterAndGaussVariables Z i‖}

def actParameter (Z : LaterGaussExtension Y) (b : Bool) (s : Fin X.e → Ω) (P : Point Z) : Point Z := (X.mΘ b s P.1, P.2)

def Close (Z : LaterGaussExtension Y) (P P' : Point Z) : Prop := X.Close P.1 P'.1 ∧ P.2 = P'.2

def IsConjugateOfIdentity (Z : LaterGaussExtension Y) (P : Point Z) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ i, j (a i) = a i) ∧ (∀ f : productChartRing X.C₁ a, P.1 f = j f) ∧
    ∀ i, P.2 i = j (parameterAndGaussVariables Z i)

def IsGenericParameter (Z : LaterGaussExtension Y) (P : Point Z) (s : Fin X.e → Ω) : Prop :=
  ‖P.2 0‖ = ‖Y.u‖ ∧ (∀ i, ‖s i * P.2 0‖ ≤ 1) ∧ ∀ (q : MvPolynomial (Fin X.e) (MvPolynomial (Fin (Z.m + 1)) (productChartRing X.C₁ a))) d,
    ‖eval₂ (P.1 : productChartRing X.C₁ a →+* Ω) P.2 (q.coeff d)‖ ≤
      ‖eval₂ (eval₂Hom (P.1 : productChartRing X.C₁ a →+* Ω) P.2) (fun i => s i * P.2 0) q‖

def LiesOver (Z : LaterGaussExtension Y) (π : productChartRing Z.R₁ a →ₐ[k] Ω) (P : Point Z) : Prop :=
  Z.IsPointUnder π P.1 ∧ ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = parameterAndGaussVariables Z i → π f = P.2 i

def IsConjugateOfLaterIdentity (Z : LaterGaussExtension Y) (P : Point Z) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ i, j (a i) = a i) ∧
    LiesOver Z ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) P

def SameUnitBall (Z : LaterGaussExtension Y) (P P' : Point Z) : Prop :=
  P = P' ∨ ∃ π π', IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π ∧ LiesOver Z π P ∧ LiesOver Z π' P' ∧ InUnitBallOf Z.R₁.x π π'

def IsGaussTuples : Prop := ∀ (Z : LaterGaussExtension Y), IsGaussTuple (normValuation Ω) K.val a 1 →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 ∧ IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple Z.Qb.fieldRange a).val Y.c 1 ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b).val Y.s' 1 ∧
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 ∧ IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 ∧
  IsGaussTuple (normValuation Ω) K.val (parameterAndGaussVariables Z) (Fin.cons Y.ru Z.r)

def TowerExtensionCompatible : Prop := LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k →
  ∀ (π : chartSubring X.C₄ →+* Ω), Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : chartSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) π →
  ∀ (π₂ : chartSubring X.C₂ →+* Ω), (∀ (b : chartSubring X.C₂) (b' : chartSubring X.C₄), (b : K) = b' → π₂ b = π b') →
  ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ i, ‖π X.ν₄ * s i‖ ≤ 1) → ∀ (b : chartSubring X.C₁) (b₃ : chartSubring X.C₃), (b : K) = b₃ →
    X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * s i) b = X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i) b₃

def TowerExtensionInverse : Prop := LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k → Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K) →
  IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ (π : chartSubring X.C₄ →+* Ω), Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : chartSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) π →
  ∀ s : Fin X.e → Ω, (∀ i, ‖π X.ν₄ * s i‖ ≤ 1) →
  ∀ (b : chartSubring X.C₂) (b' : chartSubring X.C₄), (b : K) = b' →
    X.T₃ false (Desingularization.HenselianFunctions.evalPoint (X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i)) fun i => X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i) X.ν₃ * s i) b =
      π b'

def ExistsDynamics : Prop := ∀ (Z : LaterGaussExtension Y), LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k → Z.HasBallLifting →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) →
  ∃ D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω), D.Lev = levelSet Z ∧ D.Θ = actParameter Z true ∧ D.Θi = actParameter Z false ∧ D.Close = Close Z ∧
    D.E0 = IsConjugateOfIdentity Z ∧ D.E1 = IsConjugateOfLaterIdentity Z ∧ D.Gen = IsGenericParameter Z ∧ D.b1 = SameUnitBall Z ∧
    (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) ∧ (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1)

def identityPoint (Z : LaterGaussExtension Y) : Point Z := ((productChartRing X.C₁ a).val, parameterAndGaussVariables Z)

noncomputable def polynomialConstants (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) : Fin X.e → Ω :=
  fun i => Polynomial.aeval (Z.b j / Y.u) (c i)

def ExistsSpecializationAndChart : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)), D.Lev = levelSet Z → D.Θ = actParameter Z true →
  D.Θi = actParameter Z false → D.Close = Close Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOfLaterIdentity Z → D.Gen = IsGenericParameter Z → D.b1 = SameUnitBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k → (∀ i, Z.R₁.IsMultipleOfFullMonomial (parameterAndGaussVariables Z i)) →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 →
  Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K) →
  ∀ A₂ : Subalgebra k Ω, IsAffineModel (normValuation Ω) K A₂ →
  (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂ →
  ∀ (C₂' : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₂' : Subalgebra k Ω),
    IsAffineModel (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) A₂' → (C₂'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂' →
    C₂'.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin k (Set.range (parameterAndGaussVariables Z))) → X.C₂.R ≤ C₂'.R →
    (∀ i, C₂'.IsMonomial (X.C₂.x i)) → (∀ i, C₂'.IsMonomial (parameterAndGaussVariables Z i)) → ((X.ν₂ : K) : Ω) / Y.u ∈ C₂'.R →
    (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)) →
    (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (parameterAndGaussVariables Z) ∪ Set.range C₂'.x ∪ Z₁))) →
  ∃ (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (A₁' : Subalgebra k Ω) (C' : MonomialChart (normValuation Ω) ϑ.fieldRange),
    (∃ c : Fin X.e → Polynomial k, ∀ π₂ : chartSubring X.C₂ →+* Ω, (∀ b : chartSubring X.C₂, π₂ b = ((b : K) : Ω)) → ∀ (b : chartSubring X.C₁)
      (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) →
        ϑ f = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * (polynomialConstants Z j c i / Y.u)) b) ∧
    (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = parameterAndGaussVariables Z i → ϑ f = parameterAndGaussVariables Z i) ∧
    IsAffineModel (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) A₁' ∧
    (X.C₁.R : Set Ω) ⊆ localizationSetAtCenter (normValuation Ω) A₁' ∧ (∀ i, parameterAndGaussVariables Z i ∈ A₁') ∧
    (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ A₁' → ϑ f ∈ localHenselization (normValuation Ω) C₂'.R) ∧
    (∀ f ∈ A₂', f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization (normValuation Ω) C'.R) ∧
    C'.HasMonomialDenominatorsOver ((A₁'.comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map ϑ) ∧
    (∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1) ∧
    ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization (normValuation Ω) C'.R → ∀ P : Point Z,
      P ∈ D.disc (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S C'.x π ∧
        (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
        (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = parameterAndGaussVariables Z i → P.2 i = π z

def UnitBallEq (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) : Prop :=
  ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization (normValuation Ω) R₀.R → ∀ P : Point Z,
    P ∈ D.disc (identityPoint Z) (Y.s' / fun _ => Y.u) ↔ ∃ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S R₀.x π ∧
      (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = π z) ∧
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = parameterAndGaussVariables Z i → P.2 i = π z

def ExistsStableToricRefinement : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)), D.Lev = levelSet Z → D.Θ = actParameter Z true →
  D.Θi = actParameter Z false → D.Close = Close Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOfLaterIdentity Z → D.Gen = IsGenericParameter Z → D.b1 = SameUnitBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k → IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 →
  p.Prime → CharP k p → ∀ (J : Set (Fin n)),
  (∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) →
  (∀ g, IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g → IsStableInHenselization Z.R₁ a g) →
  ∀ (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), UnitBallEq Z D R₀ →
  R₀.HasMonomialDenominatorsOver A₀ → A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (parameterAndGaussVariables Z)) →
  (∀ i, R₀.IsMonomial (X.C₂.x i)) → (X.C₂.R : Set Ω) ⊆ R₀.R →
  ∃ R₀' : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), IsToricRefinement R₀ R₀' ∧ ∀ R₀'', (R₀'' = R₀' ∨ IsToricRefinement R₀' R₀'') →
    (∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → g Y.u = Y.u →
      (∀ i, g (Z.b i) = Z.b i) → IsStableInHenselization R₀'' a g) ∧
    ∀ g, IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → IsStableInHenselization R₀'' a g

end
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
