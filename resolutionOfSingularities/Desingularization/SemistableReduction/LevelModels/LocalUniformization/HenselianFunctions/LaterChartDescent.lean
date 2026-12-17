import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianLetterExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

noncomputable def corank (K : IntermediateField k Ω) : ℕ :=
  (Algebra.trdeg k K).toNat - (rationalRank k (restrictValuation (normValuation Ω) K) + residueTrdeg k (restrictValuation (normValuation Ω) K))

def IsLetterOfFamily (Φ : ParameterFamily K a) (j : Fin N) (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1) : Prop :=
  Φ.ActsTriviallyOnGraded ∧ (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖) ∧
    ∀ a' Q Q', PreservesValuation (normValuation Ω) Q → Φ.IsTranslate true a' Q Q' → Q' = ℓ.act Q ![a' j]

structure PushedValuationData (X : ChartTower p K a FF ℓA) where
  u : Ω
  ru : ℝ≥0
  s' : Fin X.e → Ω
  c : Fin X.e → Ω
  ru_pos : 0 < ru
  ru_lt : ru < 1
  ru_gt : 1 < X.ρ * ru
  indep : ∀ m : ℕ, 0 < m → ∀ h ∈ K, ru ^ m ≠ ‖h‖₊
  gauss : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append ![u] (Fin.append s' c)) (Fin.append ![ru] 1)
  Q : adjoinParams K ![u] →ₐ[k] Ω
  Q_u : ∀ f : adjoinParams K ![u], (f : Ω) = u → Q f = u
  Q_eq : ∀ (b : chartSubring X.C₃) (f : adjoinParams K ![u]), (f : Ω) = ((b : K) : Ω) →
    Q f = X.T₄ (evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (s' i / u)) b
  FF₁ : Fin n → ParameterFamily Q.fieldRange (Fin.append a c)
  Θp : ParameterFamily Q.fieldRange (Fin.append a c)
  τ : ParameterFamily Q.fieldRange (Fin.append a c)
  gauss₁ : IsGaussTuple (normValuation Ω) Q.fieldRange.val (Fin.append a c) 1
  pushedFamily_apply_pushedVar : (∀ t, (FF₁ t).g u = u) ∧ Θp.g u = u
  ind : ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) → ∀ π, IsCentredPoint S X.C₂.x π →
    (∀ (f : adjoinParams K ![u]) (f' : S), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → π f' = Q f) → (∀ i (f' : S), (f' : Ω) = a i → π f' = a i) →
    ∀ t (f : adjoinParams K ![u]), (f : Ω) ∈ X.C₁.R → ∀ f' : S,
      ((f' : Ω) = (FF t).g f → (FF₁ t).g (Q f) = π f') ∧ ((f' : Ω) = (FF t).g.symm f → (FF₁ t).g.symm (Q f) = π f')
  ind' : ∀ (Qa : adjoinParams (adjoinParams K ![u]) a →ₐ[k] Ω), (∀ (f : adjoinParams K ![u]) (f' : adjoinParams (adjoinParams K ![u]) a), (f : Ω) = f' → Qa f' = Q f) →
    (∀ i (f' : adjoinParams (adjoinParams K ![u]) a), (f' : Ω) = a i → Qa f' = a i) →
    ∀ t (f : adjoinParams K ![u]) (h : adjoinParams (adjoinParams K ![u]) a), (f : Ω) ∈ K → (FF t).g f = h → (FF₁ t).g (Q f) = Qa h
  Θp_eq : ∀ (π : chartSubring X.C₂ →+* Ω), (∀ (b : chartSubring X.C₂) (f : adjoinParams K ![u]), (f : Ω) = ((b : K) : Ω) → π b = Q f) →
    ∀ (b : chartSubring X.C₁) (f : adjoinParams K ![u]), (f : Ω) = ((b : K) : Ω) →
      Θp.g (Q f) = X.T₂ true (evalPoint π fun i => π X.ν₂ * (c i / u)) b ∧
      Θp.g.symm (Q f) = X.T₂ false (evalPoint π fun i => π X.ν₂ * (c i / u)) b
  τ_eq : (∀ f : adjoinParams K ![u], (f : Ω) ∈ K → τ.g (Q f) = Q f) ∧ ∃ l, τ.g u = u * (1 + Fin.append a c l)
  grp : (∀ t, (FF₁ t).HasGroupLaw) ∧ Θp.HasGroupLaw ∧ τ.HasGroupLaw
  full : IsFull (normValuation Ω) Q.fieldRange
  cor_lt : corank Q.fieldRange < corank K
  rank_eq : rationalRank k (restrictValuation (normValuation Ω) Q.fieldRange) = rationalRank k (restrictValuation (normValuation Ω) (adjoinParams K ![u]))

structure LaterGaussExtension {X : ChartTower p K a FF ℓA} (Y : PushedValuationData X) where
  m : ℕ
  b : Fin m → Ω
  r : Fin m → ℝ≥0
  r_mem : ∀ i, 0 < r i ∧ r i < 1
  gauss : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r
  Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω
  Qb_Q : ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f
  Qb_b : ∀ i (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i
  A₁ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω
  hA₁ : IsAffineModel (normValuation Ω) K A₁ ∧ (X.C₁.R : Set Ω) = localizationAtCenter (normValuation Ω) A₁
  R₁ : ValuationChart (normValuation Ω) Qb.fieldRange
  den : R₁.HasMonomialDenominatorsOver (((A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range b))).comap ((adjoinParams (adjoinParams K ![Y.u]) b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Qb))
  mono : R₁.IsMonomial Y.u ∧ ∀ i, R₁.IsMonomial (b i)
  above : ∀ f : adjoinParams (adjoinParams K ![Y.u]) b, (f : Ω) ∈ X.C₃.R → Qb f ∈ R₁.R ∧ (‖(f : Ω)‖ < 1 → R₁.IsGroundMaximalIdealMultiple (Qb f)) ∧
    (X.C₃.IsMonomial f → R₁.IsMonomial (Qb f))
  nu : ∀ f : adjoinParams (adjoinParams K ![Y.u]) b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁.IsGroundMaximalIdealMultiple (Qb f)

variable {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def LaterGaussExtension.LiesUnder (Z : LaterGaussExtension Y) (π : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (Q₀ : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop :=
  (∀ (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (f₀ : productChartRing X.C₁ a) (f₁ : productChartRing Z.R₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
    (f₁ : Ω) = Z.Qb f → Q₀ f₀ = π f₁) ∧
  ∀ i (f₀ : productChartRing X.C₁ a) (f₁ : productChartRing Z.R₁ a), (f₀ : Ω) = a i → (f₁ : Ω) = a i → Q₀ f₀ = π f₁

def InSameUnitBall {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} (x : Fin r → Ω) (π π' : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop :=
  (∀ f, ‖π' f - π f‖ < 1) ∧ ∀ i (f : B), (f : Ω) = x i → ‖π' f - π f‖ < ‖π f‖

def LaterGaussExtension.HasBallProperty (Z : LaterGaussExtension Y) : Prop := ∀ π Q₀ Q₁, IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π → Z.LiesUnder π Q₀ → X.Close Q₀ Q₁ →
  ∃ π', InSameUnitBall Z.R₁.x π π' ∧ Z.LiesUnder π' Q₁ ∧
    ∀ f : productChartRing Z.R₁ a, ((f : Ω) = Y.u ∨ ∃ i, (f : Ω) = Z.b i) → π' f = π f

def IsNormPreservingTorusAction (L : Set Ω) (z : Set Ω) {N' : ℕ} (a : Fin N' → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ i, g (a i) = a i) ∧ (∀ f ∈ L, g f = f) ∧ ∀ y ∈ z, g y = y ∨ ∃ l, g y = y * (1 + a l)

def IsTranslateAlongLetterLine (X : ChartTower p K a FF ℓA) (l : Fin nA) (c : Ω) (emb : K → Ω) (z : Set Ω) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    (π π' : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop :=
  (∀ f : B, (f : Ω) ∈ z → π' f = π f) ∧ ∀ π₂ : chartSubring X.C₂ →+* Ω, (∀ (b : chartSubring X.C₂) (f : B), (f : Ω) = emb b → π₂ b = π f) →
    ∀ (b : chartSubring X.C₁) (f : B), (f : Ω) = emb b → π' f = X.TA l (evalPoint π₂ fun _ => π₂ X.νA * c) b

def LaterGaussExtension.HasDescendedChart (Z : LaterGaussExtension Y) (J : Set (Fin n)) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (Ψ : Finset Ω) : Prop :=
  ∃ R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b), R₀.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range Z.b))) ∧
    (∀ i, R₀.IsMonomial (X.C₂.x i)) ∧ R₀.IsAdaptedMonomial Y.u ∧ (∀ i, R₀.IsAdaptedMonomial (Z.b i)) ∧ (∀ ψ ∈ Ψ, R₀.IsAdaptedMonomial ψ) ∧
    (∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinParams K a, g f = (FF t).g f) → g Y.u = Y.u →
      (∀ i, g (Z.b i) = Z.b i) → IsStable R₀ a g) ∧
    (∀ g, IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → IsStable R₀ a g) ∧
    ∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : Z.R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      (∃ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ ∀ π₂ : chartSubring X.C₂ →+* Ω,
        (∀ (b : chartSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) → ∀ (b : chartSubring X.C₁) (f₁ : Z.R₁.R),
        (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) → π₁ f₁ = X.T₂ true (evalPoint π₂ fun i => π₂ X.ν₂ * s i) b) ∧
      ∀ l c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsTranslateAlongLetterLine X l c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsTranslateAlongLetterLine X l c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁')
end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}
def HasGroupLawApproximation (X : ChartTower p K a FF ℓA) : Prop := ∀ t, ∃ (c : Fin N → K) (a' a'' : Fin N → Ω) (Q₁ Q₂ Q₃ : K →ₐ[k] Ω)
  (C : ValuationChart (normValuation Ω) K) (j' j'' jm : Ω ≃ₐ[k] Ω) (ϖ : Ω),
  (∀ i, (c i : Ω) ∈ X.C₁.R) ∧ IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1 ∧ X.C₁.IsRefinedBy C ∧ C.IsRefinedBy X.C₂ ∧
  (∀ z, ‖j' z‖ = ‖z‖ ∧ ‖j'' z‖ = ‖z‖ ∧ ‖jm z‖ = ‖z‖) ∧ (∀ f ∈ K, j' f = f ∧ jm f = f) ∧ (∀ f : K, j'' f = Q₁ f) ∧
  (∀ i, j' (a i) = a' i ∧ j'' (a i) = a'' i ∧ jm (a i) = a' i + a'' i + c i * a' i * a'' i) ∧
  (∀ f : K, Q₁ f = j' ((FF t).g f) ∧ Q₂ f = j'' ((FF t).g f) ∧ Q₃ f = jm ((FF t).g f)) ∧
  (∀ f ∈ X.C₁.R, (FF t).g f ∈ localHenselization (normValuation Ω) (productChartRing C a)) ∧ (∀ f ∈ C.R, (FF t).g f ∈ localHenselization (normValuation Ω) (productChartRing X.C₂ a)) ∧
  (∀ i, (FF t).g (C.x i) / C.x i ∈ localHenselization (normValuation Ω) (productChartRing X.C₂ a)) ∧
  X.C₂.IsMonomial ϖ ∧ ‖ϖ‖₊ ≤ X.θ ∧ (∀ f : K, (f : Ω) ∈ X.C₁.R → ‖Q₂ f - Q₃ f‖ < 1) ∧
  ∀ i (f : K), (f : Ω) = X.C₁.coord i → (Q₂ f - Q₃ f) / (ϖ * X.C₁.logScale i) ∈ localHenselization (normValuation Ω) (productChartRing X.C₂ (Fin.append a' a''))
end

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def ExistsChartTower : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) →
  HasMonomialLocalUniformization (normValuation _) K → IsFull (normValuation _) K → HasPositiveCorank (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a), (∀ t, (FF t).HasGroupLaw) → ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : StartingFamilyData (FF t₀) j₀)
  (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1), (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) →
  ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ)), IsAffineModel (normValuation _) K A → ∀ S₁ : Finset (AbsorbingWords.RealHahnSeriesField κ), (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) →
  ∃ (C₁ : ValuationChart (normValuation _) K) (ρA : ℝ≥0), C₁.HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ 1 < ρA ∧
    ∀ S₂ : Finset (AbsorbingWords.RealHahnSeriesField κ), (∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) → ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧ 1 ≤ X.e ∧
      (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ HasGroupLawApproximation X ∧
      ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ (P : K →ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ) (s : Fin X.e → AbsorbingWords.RealHahnSeriesField κ), PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) →
        X.Θ.act P s f = P f ∧ X.Θi.act P s f = P f

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def ExistsPushedValuation : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ) (T : Fin j → AbsorbingWords.RealHahnSeriesField κ),
  Algebra.EssFiniteType gr.Eb K₀ → AlgebraicIndependent K₀ T → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ → IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) →
  IsFull (normValuation _) (adjoinParams K₀ T) → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) (adjoinParams K₀ T).val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a), (∀ i, ∃ t, (FF t).IsTorusAction K₀ T i) →
  ∀ (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA),
  1 ≤ X.e → HasGroupLawApproximation X → ∀ M : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ), Algebra.trdeg gr.Eb M < Cardinal.aleph0 →
  ∃ Y : PushedValuationData X, IsGaussTuple (normValuation _) (M ⊔ adjoinParams (adjoinParams K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def LaterBallLemma : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) →
  HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a)
  (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X) (Z : LaterGaussExtension Y),
  IsFull (normValuation _) K → Z.HasBallProperty

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def DescentToLaterChart : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) →
  ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), 0 < N → IsGaussTuple (normValuation _) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a)
  (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X) (Z : LaterGaussExtension Y),
  Z.HasBallProperty → (∃ j, Z.r j = Y.ru) → ∀ (J : Set (Fin n)) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ)), IsAffineModel (normValuation _) K A₂ → (X.C₂.R : Set _) = localizationAtCenter (normValuation _) A₂ →
  (∀ t ∈ J, ∃ g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    IsStable Z.R₁ (Fin.append a Y.c) g) →
  (∃ g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    IsStable Z.R₁ (Fin.append a Y.c) g) →
  (∀ g, IsNormPreservingTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g → IsStable Z.R₁ a g) →
  ∀ Ψ : Finset (AbsorbingWords.RealHahnSeriesField κ), (∀ ψ ∈ Ψ, ∃ (μ : AbsorbingWords.RealHahnSeriesField κ) (e₀ : ℤ) (e : Fin Z.m → ℤ), X.C₂.IsMonomial μ ∧ ψ = μ * Y.u ^ e₀ * laurentMonomial Z.b e) →
  Z.HasDescendedChart J A₂ Ψ

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
