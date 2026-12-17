import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.HahnFieldEmbeddings.AdditivePointMap
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {κg : Subfield Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def IsLetterOfFamily (Φ : AutomorphismFamily κg K a) (j : Fin N) (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1) : Prop :=
  Φ.IsResiduallyTrivial ∧ (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖) ∧
    (∀ a' Q Q', PreservesValuation (normValuation Ω) Q → Φ.MovesTo true a' Q Q' → Q' = ℓ.act Q ![a' j]) ∧ ℓ.gr = groundComapSubfield κg K

structure PushedValuationWithFamilies (X : ChartTower p K a FF ℓA) where
  u : Ω
  ru : ℝ≥0
  s' : Fin X.e → Ω
  c : Fin X.e → Ω
  ru_pos : 0 < ru
  ru_lt : ru < 1
  ru_gt : 1 < X.ρ * ru
  indep : ∀ m : ℕ, 0 < m → ∀ h ∈ K, ru ^ m ≠ ‖h‖₊
  gauss : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append ![u] (Fin.append s' c)) (Fin.append ![ru] 1)
  Q : adjoinTuple K ![u] →ₐ[k] Ω
  Q_u : ∀ f : adjoinTuple K ![u], (f : Ω) = u → Q f = u
  Q_eq : ∀ (b : centerSubring X.C₃) (f : adjoinTuple K ![u]), (f : Ω) = ((b : K) : Ω) →
    Q f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (s' i / u)) b
  FF₁ : Fin n → AutomorphismFamily (movedGround κg Q) Q.fieldRange (Fin.append a c)
  Θp : AutomorphismFamily (movedGround κg Q) Q.fieldRange (Fin.append a c)
  τ : AutomorphismFamily (movedGround κg Q) Q.fieldRange (Fin.append a c)
  gauss₁ : IsGaussTuple (normValuation Ω) Q.fieldRange.val (Fin.append a c) 1
  pushedFamilies_apply_gaussVariable_eq : (∀ t, (FF₁ t).g u = u) ∧ Θp.g u = u
  ind : ∀ (S : Subalgebra k Ω), (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) → ∀ π, IsCentredPoint S X.C₂.x π →
    (∀ (f : adjoinTuple K ![u]) (f' : S), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → π f' = Q f) → (∀ i (f' : S), (f' : Ω) = a i → π f' = a i) →
    ∀ t (f : adjoinTuple K ![u]), (f : Ω) ∈ X.C₁.R → ∀ f' : S,
      ((f' : Ω) = (FF t).g f → (FF₁ t).g (Q f) = π f') ∧ ((f' : Ω) = (FF t).g.symm f → (FF₁ t).g.symm (Q f) = π f')
  ind' : ∀ (Qa : adjoinTuple (adjoinTuple K ![u]) a →ₐ[k] Ω), (∀ (f : adjoinTuple K ![u]) (f' : adjoinTuple (adjoinTuple K ![u]) a), (f : Ω) = f' → Qa f' = Q f) →
    (∀ i (f' : adjoinTuple (adjoinTuple K ![u]) a), (f' : Ω) = a i → Qa f' = a i) →
    ∀ t (f : adjoinTuple K ![u]) (h : adjoinTuple (adjoinTuple K ![u]) a), (f : Ω) ∈ K → (FF t).g f = h → (FF₁ t).g (Q f) = Qa h
  Θp_eq : ∀ (π : centerSubring X.C₂ →+* Ω), (∀ (b : centerSubring X.C₂) (f : adjoinTuple K ![u]), (f : Ω) = ((b : K) : Ω) → π b = Q f) →
    ∀ (b : centerSubring X.C₁) (f : adjoinTuple K ![u]), (f : Ω) = ((b : K) : Ω) →
      Θp.g (Q f) = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₂ * (c i / u)) b ∧
      Θp.g.symm (Q f) = X.T₂ false (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₂ * (c i / u)) b
  τ_eq : (∀ f : adjoinTuple K ![u], (f : Ω) ∈ K → τ.g (Q f) = Q f) ∧ ∃ l, τ.g u = u * (1 + Fin.append a c l)
  grp : (∀ t, (FF₁ t).HasGroupLaw) ∧ Θp.HasGroupLaw ∧ τ.HasGroupLaw
  full : IsFull (normValuation Ω) Q.fieldRange
  cor_lt : corank (movedGround κg Q) Q.fieldRange < corank κg K
  rank_eq : Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) Q.fieldRange) = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple K ![u]))
  vff : IsValuedFunctionFieldOverGround (movedGround κg Q) Q.fieldRange
  lnk : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : adjoinTuple K ![u], (c : Ω) ∈ κg → ‖Q c - c‖ ≤ ρ

noncomputable abbrev PushedValuationWithFamilies.pushedGround {X : ChartTower p K a FF ℓA} (Y : PushedValuationWithFamilies X) : Subfield Ω := movedGround κg Y.Q

structure GaussExtension {X : ChartTower p K a FF ℓA} (Y : PushedValuationWithFamilies X) where
  m : ℕ
  b : Fin m → Ω
  r : Fin m → ℝ≥0
  r_mem : ∀ i, 0 < r i ∧ r i < 1
  gauss : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r
  Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω
  Qb_Q : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f
  Qb_b : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i
  A₁ : Subalgebra k Ω
  hA₁ : IsAffineModel κg (normValuation Ω) K A₁ ∧ (X.C₁.R : Set Ω) = centerLocalization (normValuation Ω) A₁
  R₁ : ValuationChart (normValuation Ω) Qb.fieldRange
  den : R₁.HasMonomialDenominators (((A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range b))).comap (adjoinTuple (adjoinTuple K ![Y.u]) b).val).map Qb)
  mono : R₁.IsMonomial Y.u ∧ ∀ i, R₁.IsMonomial (b i)
  above : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) b, (f : Ω) ∈ X.C₃.R → Qb f ∈ R₁.R ∧ (‖(f : Ω)‖ < 1 → R₁.IsMultipleOfFullMonomial (Qb f)) ∧
    (X.C₃.IsMonomial f → R₁.IsMonomial (Qb f))
  nu : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁.IsMultipleOfFullMonomial (Qb f)

variable {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def GaussExtension.LiesUnder (Z : GaussExtension Y) (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Q₀ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) : Prop :=
  (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
    (f₁ : Ω) = Z.Qb f → Q₀ f₀ = π f₁) ∧
  ∀ i (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f₀ : Ω) = a i → (f₁ : Ω) = a i → Q₀ f₀ = π f₁

def IsInUnitBallOf {B : Subalgebra k Ω} {r : ℕ} (x : Fin r → Ω) (π π' : B →ₐ[k] Ω) : Prop :=
  (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖π' f - π f‖ ≤ θu) ∧ ∀ i (f : B), (f : Ω) = x i → ‖π' f - π f‖ < ‖π f‖

def GaussExtension.LiftsCloseMoves (Z : GaussExtension Y) : Prop := ∀ π Q₀ Q₁, IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π → Z.LiesUnder π Q₀ → X.Close Q₀ Q₁ →
  ∃ π', IsInUnitBallOf Z.R₁.x π π' ∧ Z.LiesUnder π' Q₁ ∧
    ∀ f : centerSubalgebraSupAdjoin Z.R₁ a, ((f : Ω) = Y.u ∨ ∃ i, (f : Ω) = Z.b i) → π' f = π f

def IsTorusAction (L : Set Ω) (z : Set Ω) {N' : ℕ} (a : Fin N' → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ i, g (a i) = a i) ∧ (∀ f ∈ L, g f = f) ∧ ∀ y ∈ z, g y = y ∨ ∃ l, g y = y * (1 + a l)

def IsOneVariableTranslate (X : ChartTower p K a FF ℓA) (l : Fin nA) (c : Ω) (emb : K → Ω) (z : Set Ω) {B : Subalgebra k Ω}
    (π π' : B →ₐ[k] Ω) : Prop :=
  (∀ f : B, (f : Ω) ∈ z → π' f = π f) ∧ ∀ π₂ : centerSubring X.C₂ →+* Ω, (∀ (b : centerSubring X.C₂) (f : B), (f : Ω) = emb b → π₂ b = π f) →
    ∀ (b : centerSubring X.C₁) (f : B), (f : Ω) = emb b → π' f = X.TA l (Desingularization.HenselianFunctions.evalPoint π₂ fun _ => π₂ X.νA * c) b

def GaussExtension.HasDescendedChart (Z : GaussExtension Y) (J : Set (Fin n)) (A₂ : Subalgebra k Ω) (Ψ : Finset Ω) : Prop :=
  ∃ R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), R₀.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))) ∧
    (∀ i, R₀.IsMonomial (X.C₂.x i)) ∧ R₀.IsAdaptedMonomial Y.u ∧ (∀ i, R₀.IsAdaptedMonomial (Z.b i)) ∧ (∀ ψ ∈ Ψ, R₀.IsAdaptedMonomial ψ) ∧
    (∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → g Y.u = Y.u →
      (∀ i, g (Z.b i) = Z.b i) → MapsCenterToHenselization κg R₀ a g) ∧
    (∀ g, IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → MapsCenterToHenselization κg R₀ a g) ∧
    ∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : Z.R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      (∃ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ ∀ π₂ : centerSubring X.C₂ →+* Ω,
        (∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) → ∀ (b : centerSubring X.C₁) (f₁ : Z.R₁.R),
        (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) → π₁ f₁ = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * s i) b) ∧
      ∀ l c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneVariableTranslate X l c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsOneVariableTranslate X l c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁')
end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {κg : Subfield Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}
def GroupLawCompatible (X : ChartTower p K a FF ℓA) : Prop := ∀ t, ∃ (c : Fin N → K) (a' a'' : Fin N → Ω) (Q₁ Q₂ Q₃ : K →ₐ[k] Ω)
  (C : ValuationChart (normValuation Ω) K) (j' j'' jm : Ω ≃ₐ[k] Ω) (ϖ : Ω),
  (∀ i, (c i : Ω) ∈ X.C₁.R) ∧ IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1 ∧ X.C₁.IsDominatedBy C ∧ C.IsDominatedBy X.C₂ ∧
  (∀ z, ‖j' z‖ = ‖z‖ ∧ ‖j'' z‖ = ‖z‖ ∧ ‖jm z‖ = ‖z‖) ∧ (∀ f ∈ K, j' f = f ∧ jm f = f) ∧ (∀ f : K, j'' f = Q₁ f) ∧
  (∀ i, j' (a i) = a' i ∧ j'' (a i) = a'' i ∧ jm (a i) = a' i + a'' i + c i * a' i * a'' i) ∧
  (∀ f : K, Q₁ f = j' ((FF t).g f) ∧ Q₂ f = j'' ((FF t).g f) ∧ Q₃ f = jm ((FF t).g f)) ∧
  (∀ f ∈ X.C₁.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a)) ∧ (∀ f ∈ C.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) ∧
  (∀ i, (FF t).g (C.x i) / C.x i ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) ∧
  X.C₂.IsMonomial ϖ ∧ ‖ϖ‖₊ ≤ X.θ ∧ (∃ θu : ℝ, θu < 1 ∧ ∀ f : K, (f : Ω) ∈ X.C₁.R → ‖Q₂ f - Q₃ f‖ ≤ θu) ∧
  ∀ i (f : K), (f : Ω) = X.C₁.coords i → (Q₂ f - Q₃ f) / (ϖ * X.C₁.logNormalizer i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ (Fin.append a' a''))
end

open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords in
def ExistsChartTower : Prop := StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsValuedFunctionFieldOverGround κg K →
  HasLocalMonomialization κg (normValuation _) K → IsFull (normValuation _) K → CorankPos κg K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a), (∀ t, (FF t).HasGroupLaw) → ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : EntireAdditiveFamilyData (FF t₀) j₀)
  (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1), (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) →
  ∀ (A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsAffineModel κg (normValuation _) K A → ∀ S₁ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) →
  ∃ (C₁ : ValuationChart (normValuation _) K) (ρA : ℝ≥0), C₁.HasMonomialDenominators A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ 1 < ρA ∧
    ∀ S₂ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) → ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧ 1 ≤ X.e ∧
      (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ GroupLawCompatible X ∧
      ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P s, PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) →
        X.Θ.act P s f = P f ∧ X.Θi.act P s f = P f

open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords in
def ExistsPushedValuationWithFamilies : Prop := StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ) (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ),
  IsSmallFiniteTypeOverGround κg K₀ → AlgebraicIndependent K₀ T → HasLocalMonomializationAtThick κg (normValuation _) K₀ → IsValuedFunctionFieldOverGround κg (adjoinTuple K₀ T) →
  IsFull (normValuation _) (adjoinTuple K₀ T) → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation _) (adjoinTuple K₀ T).val a 1 →
  ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a), (∀ i, ∃ t, (FF t).IsTorusAction K₀ T i) →
  ∀ (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p (adjoinTuple K₀ T) a FF ℓA),
  1 ≤ X.e → GroupLawCompatible X → ∀ M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ), IsSmall M →
  ∃ Y : PushedValuationWithFamilies X, IsGaussTuple (normValuation _) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)

open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords in
def LiftsCloseMovesOfFull : Prop := StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsValuedFunctionFieldOverGround κg K →
  HasLocalMonomialization κg (normValuation _) K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation _) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a)
  (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X) (Z : GaussExtension Y),
  IsFull (normValuation _) K → Z.LiftsCloseMoves

open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords in
def HasChartDescent : Prop := StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsValuedFunctionFieldOverGround κg K →
  ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), 0 < N → IsGaussTuple (normValuation _) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a)
  (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X) (Z : GaussExtension Y),
  Z.LiftsCloseMoves → (∃ j, Z.r j = Y.ru) → ∀ (J : Set (Fin n)) (A₂ : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsAffineModel κg (normValuation _) K A₂ → (X.C₂.R : Set _) = centerLocalization (normValuation _) A₂ →
  (∀ t ∈ J, ∃ g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) →
  (∃ g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) →
  (∀ g, IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g → MapsCenterToHenselization Y.pushedGround Z.R₁ a g) →
  ∀ Ψ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ ψ ∈ Ψ, ∃ (μ : Desingularization.AbsorbingWords.RealHahnSeries κ) (e₀ : ℤ) (e : Fin Z.m → ℤ), X.C₂.IsMonomial μ ∧ ψ = μ * Y.u ^ e₀ * laurentMonomial Z.b e) →
  Z.HasDescendedChart J A₂ Ψ

end Desingularization.LogResolution.PushedBall
