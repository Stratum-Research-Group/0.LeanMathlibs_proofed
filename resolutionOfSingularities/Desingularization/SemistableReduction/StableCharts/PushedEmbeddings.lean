import Desingularization.SemistableReduction.StableCharts.DescentCharts
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

def HenselianFunctionsAreRestrictedPowerSeries : Prop := ∀ (A : Type u) [CommRing A] (I : Ideal A) (F : Type u) [NormedField F] [IsUltrametricDist F]
  [CompleteSpace F] (e : ℕ) (f : (MvPolynomial (Fin e) A →+* F) → F) (b₀ : MvPolynomial (Fin e) A),
  Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (I.map MvPolynomial.C) f b₀ →
  ∃ c : (A →+* F) → (Fin e →₀ ℕ) → F, (∀ d, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => c π d) (b₀.coeff d)) ∧
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → (∀ d, ‖c π d‖ ≤ 1) ∧ Tendsto (c π) cofinite (𝓝 0) ∧
      ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) → HasSum (fun d => c π d * ∏ i, σ i ^ d i) (f (eval₂Hom π σ))

def IsGaussTupleOver {F : Type u} [NormedField F] (S : Set F) {e : ℕ} (σ : Fin e → F) (r : ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin e) F, (∀ d, p.coeff d ∈ S) → ∀ d, ‖p.coeff d‖ * r ^ d.degree ≤ ‖MvPolynomial.eval σ p‖

def RestrictedPowerSeriesGaussNorm : Prop := ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (S : Subfield F) (e : ℕ)
  (σ : Fin e → F) (r : ℝ), 0 < r → r ≤ 1 → IsGaussTupleOver (S : Set F) σ r → (∀ i, ‖σ i‖ ≤ r) →
  ∀ c : (Fin e →₀ ℕ) → F, Tendsto c cofinite (𝓝 0) → (∀ d, c d ∈ closure (S : Set F)) →
  ∃ d₀, ‖∑' d, c d * ∏ i, σ i ^ d i‖ = ‖c d₀‖ * r ^ d₀.degree ∧ ∀ d, ‖c d‖ * r ^ d.degree ≤ ‖c d₀‖ * r ^ d₀.degree

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

structure PushedEmbedding (X : ChartTowerData p K a FF ℓA) where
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
  Q_eq : ∀ (b : chartSubring X.C₃) (f : adjoinTuple K ![u]), (f : Ω) = ((b : K) : Ω) →
    Q f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (s' i / u)) b

def PushedEmbeddingSpec {X : ChartTowerData p K a FF ℓA} (Y : PushedEmbedding X) : Prop :=
  (∀ f : adjoinTuple K ![Y.u], (f : Ω) ∈ X.C₃.R → ‖Y.Q f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖Y.Q f‖ < 1) ∧ ‖Y.Q f - f‖ < 1) ∧
  (∀ i (f : adjoinTuple K ![Y.u]), (f : Ω) = X.C₃.x i → ‖Y.Q f‖ = ‖X.C₃.x i‖) ∧
  corank Y.Q.fieldRange < corank K ∧
  Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) Y.Q.fieldRange) = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple K ![Y.u])) ∧
  Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) Y.Q.fieldRange)

def PushedEmbeddingMovesWithPoint {X : ChartTowerData p K a FF ℓA} (Y : PushedEmbedding X) : Prop :=
  ∀ (P : adjoinTuple K ![Y.u] →ₐ[k] Ω), IsOverValuation (normValuation Ω) (P.comp (inclusion le_sup_left)) → P (inclusion le_sup_right
    ⟨Y.u, subset_adjoin k _ ⟨0, rfl⟩⟩) = Y.u →
    ∀ (s'' : Fin X.e → Ω), IsGaussTuple (normValuation Ω) (P.comp (inclusion le_sup_left)).fieldRange.val (Fin.append ![Y.u] s'')
        (Fin.append ![Y.ru] 1) →
    ∃ Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω, (∀ f, ‖Q' f‖ = ‖Y.Q f‖) ∧ Q' (inclusion le_sup_right ⟨Y.u, subset_adjoin k _ ⟨0, rfl⟩⟩) = Y.u ∧
      (∀ (b : chartSubring X.C₃) (f : adjoinTuple K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
        Q' f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (P.comp (inclusion le_sup_left)) (chartSubring X.C₄)) fun i =>
          P (inclusion le_sup_left (X.ν₄ : K)) * (s'' i / Y.u)) b) ∧
      ∀ θ : ℝ, θ < 1 → s'' = Y.s' → (∀ f : K, ‖P (inclusion le_sup_left f) - f‖ ≤ θ * ‖(f : Ω)‖) →
        ∀ f, ‖Q' f - Y.Q f‖ ≤ θ * ‖Y.Q f‖

def JacobianBoundAt (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ} (a : Fin N → Ω) (FF : Fin n → IsometricFamily K a)
    (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1) : Prop := ∀ (X : ChartTowerData p K a FF ℓA) (Y : PushedEmbedding X) (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0),
  (∀ i, 0 < r i ∧ r i < 1) → IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r →
  ∀ (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω), (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) →
  (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) →
  ∀ R₁ : MonomialChart (normValuation Ω) Qb.fieldRange, (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) b, (f : Ω) ∈ X.C₃.R → Qb f ∈ R₁.R ∧
    (X.C₃.IsMonomial f → R₁.IsMonomial (Qb f))) → R₁.IsMonomial Y.u → (∀ i, R₁.IsMonomial (b i)) →
  ∀ A₁ : Subalgebra k Ω, IsAffineModel (normValuation Ω) K A₁ → (X.C₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₁ →
  R₁.HasMonomialDenominatorsOver (((A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range b))).comap (adjoinTuple (adjoinTuple K ![Y.u]) b).val).map Qb) →
  ∃ (e : X.C₁.CoordinateIndex ⊕ Fin (m + 1) ≃ R₁.CoordinateIndex) (d : R₁.CoordinateIndex → Derivation k Qb.fieldRange Ω)
    (τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange), R₁.IsDualDerivationBasis d ∧
    (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.coordinates i → (τ (Sum.inl i) : Ω) = Qb f) ∧
    (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.logNormalizer i → (ν (Sum.inl i) : Ω) = Qb f) ∧
    (∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧ (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) ∧
    X.C₁.infLogJacobianValuation ≤ ‖Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))‖₊ ∧
    Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) ∈ R₁.R ∧
    R₁.IsMonomial (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)))

def BallLemmaAcrossValuationsAt (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ} (a : Fin N → Ω) (FF : Fin n → IsometricFamily K a)
    (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1) : Prop := ∀ (X : ChartTowerData p K a FF ℓA) (Y : PushedEmbedding X) (m : ℕ) (b : Fin m → Ω)
  (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω) (R₁ : MonomialChart (normValuation Ω) Qb.fieldRange)
  (hR : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) b, (f : Ω) ∈ X.C₁.R → Qb f ∈ R₁.R)
  (e : X.C₁.CoordinateIndex ⊕ Fin (m + 1) ≃ R₁.CoordinateIndex) (d : R₁.CoordinateIndex → Derivation k Qb.fieldRange Ω)
  (τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange), R₁.IsDualDerivationBasis d →
  (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.coordinates i → (τ (Sum.inl i) : Ω) = Qb f) →
  (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.logNormalizer i → (ν (Sum.inl i) : Ω) = Qb f) →
  (∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧ (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) →
  (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) ∈ X.C₁.R → X.C₁.IsMonomial f → R₁.IsMonomial (Qb f)) → R₁.IsMonomial Y.u → (∀ i, R₁.IsMonomial (b i)) →
  ∀ (J : R₁.R), (J : Ω) = Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) →
  ∀ (P : R₁.R →ₐ[k] Ω), IsCentredPoint R₁.R R₁.x P →
  ∀ (π : X.C₁.R →ₐ[k] Ω) (ζ : Fin (m + 1) → Ω) (δ : ℝ≥0),
    (∀ (f : X.C₁.R) (g : adjoinTuple (adjoinTuple K ![Y.u]) b) (g' : R₁.R), (g : Ω) = f → (g' : Ω) = Qb g → ‖π f - P g'‖ < 1) →
    (∀ i (f : X.C₁.R) (n : X.C₁.R) (g g' : adjoinTuple (adjoinTuple K ![Y.u]) b) (G G' : R₁.R), (f : Ω) = X.C₁.coordinates i → (n : Ω) = X.C₁.logNormalizer i →
      (g : Ω) = f → (g' : Ω) = n → (G : Ω) = Qb g → (G' : Ω) = Qb g' → ‖π f - P G‖₊ ≤ δ * ‖P G'‖₊) →
    (∀ j (G : R₁.R), (G : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j → ‖ζ j - P G‖₊ ≤ δ * ‖P G‖₊) →
    δ < ‖P J‖₊ ^ 2 →
    ∃ P' : R₁.R →ₐ[k] Ω, (∀ (f : X.C₁.R) (g : adjoinTuple (adjoinTuple K ![Y.u]) b) (g' : R₁.R), (g : Ω) = f → (g' : Ω) = Qb g →
        P' g' = π f) ∧ (∀ j (G : R₁.R), (G : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j → P' G = ζ j) ∧
      (∀ f, ‖P' f - P f‖ < 1) ∧ ∀ i (f n : R₁.R), (f : Ω) = R₁.coordinates i → (n : Ω) = R₁.logNormalizer i →
        ‖P' f - P f‖₊ * ‖P J‖₊ ≤ δ * ‖P n‖₊

def JacobianBound : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
  Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → HasLocalMonomialization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1),
  JacobianBoundAt p K a FF ℓA

def BallLemmaAcrossValuations : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
  Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → HasLocalMonomialization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1),
  BallLemmaAcrossValuationsAt p K a FF ℓA

def ExistsPushedEmbedding : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ)
  (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
  (X : ChartTowerData p K a FF ℓA), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → HasLocalMonomialization (normValuation _) K → IsGaussTuple (normValuation _) K.val a 1 → 1 ≤ X.e →
  ∀ M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ), Algebra.trdeg k M < Cardinal.aleph0 →
  ∃ Y : PushedEmbedding X, PushedEmbeddingSpec Y ∧ PushedEmbeddingMovesWithPoint Y ∧
    IsGaussTuple (normValuation _) (M ⊔ adjoinTuple K a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)
end

def ExtendsPushedEmbeddingToFamilies : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ)
  (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ), Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T → HasLocalMonomializationAtAllEmbeddings (normValuation _) K₀ →
  Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) → IsFullValuation (normValuation _) (adjoinTuple K₀ T) → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ),
  IsGaussTuple (normValuation _) (adjoinTuple K₀ T).val a 1 → ∀ (n : ℕ) (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a), (∀ i, ∃ t, (FF t).IsTorus K₀ T i) →
  ∀ (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA),
  1 ≤ X.e → IsGroupLawCompatible X → ∀ Y : PushedEmbedding X, PushedEmbeddingSpec Y → PushedEmbeddingMovesWithPoint Y →
  ∃ Z : PushedValuation X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c

end Desingularization.SemistableReduction.FormalFlows
