import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaterChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
noncomputable section
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def HenselianIsRestrictedPowerSeries : Prop := ∀ (A : Type u) [CommRing A] (I : Ideal A) (F : Type u) [NormedField F] [IsUltrametricDist F]
  [CompleteSpace F] (e : ℕ) (f : (MvPolynomial (Fin e) A →+* F) → F) (b₀ : MvPolynomial (Fin e) A),
  IsHenselianFunctionWithResidue (I.map MvPolynomial.C) f b₀ →
  ∃ c : (A →+* F) → (Fin e →₀ ℕ) → F, (∀ d, IsHenselianFunctionWithResidue I (fun π => c π d) (b₀.coeff d)) ∧
    ∀ π, IsAdmissiblePoint I π → (∀ d, ‖c π d‖ ≤ 1) ∧ Tendsto (c π) cofinite (𝓝 0) ∧
      ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) → HasSum (fun d => c π d * ∏ i, σ i ^ d i) (f (eval₂Hom π σ))

def IsGaussOver {F : Type u} [NormedField F] (S : Set F) {e : ℕ} (σ : Fin e → F) (r : ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin e) F, (∀ d, p.coeff d ∈ S) → ∀ d, ‖p.coeff d‖ * r ^ d.degree ≤ ‖MvPolynomial.eval σ p‖

def GaussNormOfRestrictedSeries : Prop := ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (S : Subfield F) (e : ℕ)
  (σ : Fin e → F) (r : ℝ), 0 < r → r ≤ 1 → IsGaussOver (S : Set F) σ r → (∀ i, ‖σ i‖ ≤ r) →
  ∀ c : (Fin e →₀ ℕ) → F, Tendsto c cofinite (𝓝 0) → (∀ d, c d ∈ closure (S : Set F)) →
  ∃ d₀, ‖∑' d, c d * ∏ i, σ i ^ d i‖ = ‖c d₀‖ * r ^ d₀.degree ∧ ∀ d, ‖c d‖ * r ^ d.degree ≤ ‖c d₀‖ * r ^ d₀.degree

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

structure PushedEmbedding (X : ChartTower p K a FF ℓA) where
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

def PreservesCenterAndLowersCorank {X : ChartTower p K a FF ℓA} (Y : PushedEmbedding X) : Prop :=
  (∀ f : adjoinParams K ![Y.u], (f : Ω) ∈ X.C₃.R → ‖Y.Q f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖Y.Q f‖ < 1) ∧ ‖Y.Q f - f‖ < 1) ∧
  (∀ i (f : adjoinParams K ![Y.u]), (f : Ω) = X.C₃.x i → ‖Y.Q f‖ = ‖X.C₃.x i‖) ∧
  corank Y.Q.fieldRange < corank K ∧
  rationalRank k (restrictValuation (normValuation Ω) Y.Q.fieldRange) = rationalRank k (restrictValuation (normValuation Ω) (adjoinParams K ![Y.u])) ∧
  IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) Y.Q.fieldRange)

def MovesPointsOverValuation {X : ChartTower p K a FF ℓA} (Y : PushedEmbedding X) : Prop :=
  ∀ (P : adjoinParams K ![Y.u] →ₐ[k] Ω), PreservesValuation (normValuation Ω) (P.comp (inclusion le_sup_left)) → P (inclusion le_sup_right
    ⟨Y.u, subset_adjoin k _ ⟨0, rfl⟩⟩) = Y.u →
    ∀ (s'' : Fin X.e → Ω), IsGaussTuple (normValuation Ω) (P.comp (inclusion le_sup_left)).fieldRange.val (Fin.append ![Y.u] s'')
        (Fin.append ![Y.ru] 1) →
    ∃ Q' : adjoinParams K ![Y.u] →ₐ[k] Ω, (∀ f, ‖Q' f‖ = ‖Y.Q f‖) ∧ Q' (inclusion le_sup_right ⟨Y.u, subset_adjoin k _ ⟨0, rfl⟩⟩) = Y.u ∧
      (∀ (b : chartSubring X.C₃) (f : adjoinParams K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
        Q' f = X.T₄ (evalPoint (restrictPoint (P.comp (inclusion le_sup_left)) (chartSubring X.C₄)) fun i =>
          P (inclusion le_sup_left (X.ν₄ : K)) * (s'' i / Y.u)) b) ∧
      ∀ θ : ℝ, θ < 1 → s'' = Y.s' → (∀ f : K, ‖P (inclusion le_sup_left f) - f‖ ≤ θ * ‖(f : Ω)‖) →
        ∀ f, ‖Q' f - Y.Q f‖ ≤ θ * ‖Y.Q f‖

def JacobianBoundFor (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ} (a : Fin N → Ω) (FF : Fin n → ParameterFamily K a)
    (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1) : Prop := ∀ (X : ChartTower p K a FF ℓA) (Y : PushedEmbedding X) (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0),
  (∀ i, 0 < r i ∧ r i < 1) → IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r →
  ∀ (Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω), (∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) →
  (∀ i (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) →
  ∀ R₁ : ValuationChart (normValuation Ω) Qb.fieldRange, (∀ f : adjoinParams (adjoinParams K ![Y.u]) b, (f : Ω) ∈ X.C₃.R → Qb f ∈ R₁.R ∧
    (X.C₃.IsMonomial f → R₁.IsMonomial (Qb f))) → R₁.IsMonomial Y.u → (∀ i, R₁.IsMonomial (b i)) →
  ∀ A₁ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) K A₁ → (X.C₁.R : Set Ω) = localizationAtCenter (normValuation Ω) A₁ →
  R₁.HasMonomialDenominatorsOver (((A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range b))).comap ((adjoinParams (adjoinParams K ![Y.u]) b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Qb)) →
  ∃ (e : X.C₁.CoordinateIndex ⊕ Fin (m + 1) ≃ R₁.CoordinateIndex) (d : R₁.CoordinateIndex → Derivation k Qb.fieldRange Ω)
    (τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange), R₁.IsDualDerivationBasis d ∧
    (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = X.C₁.coord i → (τ (Sum.inl i) : Ω) = Qb f) ∧
    (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = X.C₁.logScale i → (ν (Sum.inl i) : Ω) = Qb f) ∧
    (∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧ (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) ∧
    X.C₁.expNegEps ≤ ‖Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))‖₊ ∧
    Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) ∈ R₁.R ∧
    R₁.IsMonomial (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)))

def BallLemmaAcrossValuationsFor (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ} (a : Fin N → Ω) (FF : Fin n → ParameterFamily K a)
    (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1) : Prop := ∀ (X : ChartTower p K a FF ℓA) (Y : PushedEmbedding X) (m : ℕ) (b : Fin m → Ω)
  (Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω) (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange)
  (hR : ∀ f : adjoinParams (adjoinParams K ![Y.u]) b, (f : Ω) ∈ X.C₁.R → Qb f ∈ R₁.R)
  (e : X.C₁.CoordinateIndex ⊕ Fin (m + 1) ≃ R₁.CoordinateIndex) (d : R₁.CoordinateIndex → Derivation k Qb.fieldRange Ω)
  (τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange), R₁.IsDualDerivationBasis d →
  (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = X.C₁.coord i → (τ (Sum.inl i) : Ω) = Qb f) →
  (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = X.C₁.logScale i → (ν (Sum.inl i) : Ω) = Qb f) →
  (∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧ (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) →
  (∀ (f : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) ∈ X.C₁.R → X.C₁.IsMonomial f → R₁.IsMonomial (Qb f)) → R₁.IsMonomial Y.u → (∀ i, R₁.IsMonomial (b i)) →
  ∀ (J : R₁.R), (J : Ω) = Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) →
  ∀ (P : R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), IsCentredPoint R₁.R R₁.x P →
  ∀ (π : X.C₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (ζ : Fin (m + 1) → Ω) (δ : ℝ≥0),
    (∀ (f : X.C₁.R) (g : adjoinParams (adjoinParams K ![Y.u]) b) (g' : R₁.R), (g : Ω) = f → (g' : Ω) = Qb g → ‖π f - P g'‖ < 1) →
    (∀ i (f : X.C₁.R) (n : X.C₁.R) (g g' : adjoinParams (adjoinParams K ![Y.u]) b) (G G' : R₁.R), (f : Ω) = X.C₁.coord i → (n : Ω) = X.C₁.logScale i →
      (g : Ω) = f → (g' : Ω) = n → (G : Ω) = Qb g → (G' : Ω) = Qb g' → ‖π f - P G‖₊ ≤ δ * ‖P G'‖₊) →
    (∀ j (G : R₁.R), (G : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j → ‖ζ j - P G‖₊ ≤ δ * ‖P G‖₊) →
    δ < ‖P J‖₊ ^ 2 →
    ∃ P' : R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ (f : X.C₁.R) (g : adjoinParams (adjoinParams K ![Y.u]) b) (g' : R₁.R), (g : Ω) = f → (g' : Ω) = Qb g →
        P' g' = π f) ∧ (∀ j (G : R₁.R), (G : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j → P' G = ζ j) ∧
      (∀ f, ‖P' f - P f‖ < 1) ∧ ∀ i (f n : R₁.R), (f : Ω) = R₁.coord i → (n : Ω) = R₁.logScale i →
        ‖P' f - P f‖₊ * ‖P J‖₊ ≤ δ * ‖P n‖₊

def JacobianBound : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)),
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1),
  JacobianBoundFor p K a FF ℓA

def BallLemmaAcrossValuations : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)),
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1),
  BallLemmaAcrossValuationsFor p K a FF ℓA

def ExistsGaussPushPoint : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ)
  (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
  (X : ChartTower p K a FF ℓA), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → IsGaussTuple (normValuation _) K.val a 1 → 1 ≤ X.e →
  ∀ M : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ), Algebra.trdeg gr.Eb M < Cardinal.aleph0 →
  ∃ Y : PushedEmbedding X, PreservesCenterAndLowersCorank Y ∧ MovesPointsOverValuation Y ∧
    IsGaussTuple (normValuation _) (M ⊔ adjoinParams K a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)
end

def ExistsPushedTower : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ)
  (T : Fin j → AbsorbingWords.RealHahnSeriesField κ), Algebra.EssFiniteType gr.Eb K₀ → AlgebraicIndependent K₀ T → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ →
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) → IsFull (normValuation _) (adjoinParams K₀ T) → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ),
  IsGaussTuple (normValuation _) (adjoinParams K₀ T).val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a), (∀ i, ∃ t, (FF t).IsTorusAction K₀ T i) →
  ∀ (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA),
  1 ≤ X.e → HasGroupLawApproximation X → ∀ Y : PushedEmbedding X, PreservesCenterAndLowersCorank Y → MovesPointsOverValuation Y →
  ∃ Z : PushedValuationData X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
