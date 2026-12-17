import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
structure CentredPointData {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K)
    (P : List (LocalPresentation k K)) (p : K) : Prop where
  pt : IsPoint R
  cen : η.HasCenter R
  loc : IsLocalizationOf R η.R
  p_mem : p ∈ Desingularization.LogRegularModels.nonUnits R
  p_unit : Desingularization.LogRegularModels.IsUnitIn η.R p
  vars : IsPureTranscendentalExtension K₀.val χ
  exists_torus : ∀ i, ∃ q ∈ P, IsCoordinateTorus K₀ χ i q
  fam : ∀ q ∈ P, ∃ S, IsFamilyAt η R S q
  keeps : ∀ q ∈ P, PreservesCoeffs q.τ R ∧ MapsToUnitMultiple R q.τ p
def LiesOverRegular {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (R : Subalgebra k K) (p : K) : Prop :=
  C.R ≤ R ∧ p ∈ C.R ∧ C.IsMonomial p ∧ p / ∏ i, C.x i ∈ C.R ∧ ∃ (T : Set K) (j : K) (N : ℕ), T.Finite ∧ j ∈ C.R ∧ j ≠ 0 ∧ p ^ N / j ∈ R ∧
    (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ C.R) ∧ IsLocalizationOf (Algebra.adjoin k ((C.R : Set K) ∪ T)) R
def IsVariableTorus {K' : Type u} [Field K'] [Algebra k K'] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (b : Fin s)
    (τ : K' → MvPowerSeries Unit K') : Prop :=
  (∀ f, τ (i f) = C (i f)) ∧ ∀ b', τ (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b')
def DirectionConclusion (η : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K) (P : List (LocalPresentation k K)) (p : K) {Γ : Type} (σ : Γ → LogCoordinateSystem η)
    (α : ∀ γ, (σ γ).CoordinateIndex → SeriesAlgHom k K Unit) (gen : ∀ γ, (σ γ).CoordinateIndex → Prop) (D : ℝ) : Prop :=
  ∃ (s M : ℕ) (c : Fin s → ℝ) (ℓ : ∀ γ, (σ γ).CoordinateIndex → Fin s) (Fz : ∀ γ, (σ γ).CoordinateIndex → Prop) (B₀ : Set (Fin s)),
    (∀ b, 0 < c b ∧ c b < 1) ∧ (∀ b ∈ B₀, c b ≤ η.v p ^ M) ∧
    (∀ γ, ∃ l, gen γ l ∧ Fz γ l ∧ D * c (ℓ γ l) ≤ 1 ∧ ∀ l', ¬ Fz γ l' → D ^ 2 * c (ℓ γ l) ≤ c (ℓ γ l')) ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : Desingularization.LogRegularModels.SeminormPoint k K') (R' : Subalgebra k K')
      (E : Set K'), IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' → E.Finite → Set.range v ⊆ E →
      (∀ e ∈ E, ∃ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t) →
      IsPoint R' → R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R : Set K) ∪ E))) → η'.HasCenter R' →
      (∀ b ∈ B₀, v b / i p ^ M ∈ R') →
      ∃ (T : Set K') (j : K') (C : LogCoordinateSystem η'), T.Finite ∧ T ⊆ R' ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, (i p * ∏ t, v t) ^ n ∈ T) ∧
        C.R ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R' T j) ∧ (∀ m ∈ C.R, m ∈ Desingularization.LogRegularModels.monomials (principalIdeal (i p * ∏ t, v t)) C.R ↔ C.IsMonomial m) ∧
        (∀ q ∈ P, ∀ τ' : SeriesAlgHom k K' (Fin q.N), ExtendsFixing i v q.τ τ' → PreservesCoeffs τ' (Desingularization.LogRegularModels.spanIn R' T) ∧ C.PreservesChart τ') ∧
        (∀ b (τ' : SeriesAlgHom k K' Unit), IsVariableTorus i v b τ' → PreservesCoeffs τ' (Desingularization.LogRegularModels.spanIn R' T) ∧ C.PreservesChart τ') ∧
        ∀ γ l (α' : SeriesAlgHom k K' Unit), ExtendsFixing i v (α γ l) α' → C.PreservesChart (rescaleSeries (fun _ => v (ℓ γ l)) α') ∧
          (Fz γ l → MovesVisibly C.R {m | C.IsMonomial m} (rescaleSeries (fun _ => v (ℓ γ l)) α'))
structure DirectionHypotheses {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K)
    (P : List (LocalPresentation k K)) (p : K) {Γ : Type} (σ : Γ → LogCoordinateSystem η) (α : ∀ γ, (σ γ).CoordinateIndex → SeriesAlgHom k K Unit)
    (gen : ∀ γ, (σ γ).CoordinateIndex → Prop) (D m : ℝ) (τ : LogCoordinateSystem η) (q : SeriesAlgHom k K τ.CoordinateIndex) : Prop where
  data : CentredPointData K₀ χ η R P p
  below : ∀ γ, LiesOverRegular (σ γ) R p
  axis : ∀ γ l, (σ γ).IsCoordinateTranslation l (α γ l)
  tor : ∀ γ l, ¬ gen γ l → (∀ f ∈ K₀, α γ l f = C f) ∧ ∀ i, MapsToUnitMultiple (⊥ : Subalgebra k K) (α γ l) (χ i)
  D_ge : 1 ≤ D
  m_pos : 0 < m
  m_lt : m * D ^ 3 < 1
  wit : ∀ γ, ∃ l, ¬ IsInvariantUnderPolydisc η (fun _ => m) (α γ l)
  belowτ : LiesOverRegular τ R p
  ball : IsCoordinateBall k q τ.coord τ.isMonomialIndex
  kept : ∀ q' ∈ P, τ.PreservesChart q'.τ
  T_mem : ∀ q' ∈ P, q'.T ∈ R
end
variable (k : Type u) [Field k]

def DirectionConclusionOfInvariantBall (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K)
  (P : List (LocalPresentation k K)) (p : K) (Γ : Type) [Finite Γ] (σ : Γ → LogCoordinateSystem η) α gen (D m : ℝ) (τ : LogCoordinateSystem η) (q : SeriesAlgHom k K τ.CoordinateIndex),
  DirectionHypotheses K₀ χ η R P p σ α gen D m τ q → Algebra.trdeg k K₀ ≤ n → (∃ r, 0 < r ∧ IsInvariantUnderPolydisc η (fun _ => r) q) →
  DirectionConclusion η R P p σ α gen D
def DirectionConclusionOfNotInvariantBall (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K)
  (P : List (LocalPresentation k K)) (p : K) (Γ : Type) [Finite Γ] (σ : Γ → LogCoordinateSystem η) α gen (D m : ℝ) (τ : LogCoordinateSystem η) (q : SeriesAlgHom k K τ.CoordinateIndex),
  DirectionHypotheses K₀ χ η R P p σ α gen D m τ q → Algebra.trdeg k K₀ ≤ n → (∀ r, 0 < r → ¬ IsInvariantUnderPolydisc η (fun _ => r) q) →
  DirectionConclusion η R P p σ α gen D

structure BallGaussPointProperties : Prop where
  val : ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (q : SeriesAlgHom k K C.CoordinateIndex) (r : ℝ), IsCoordinateBall k q C.coord C.isMonomialIndex → IsLocalizationOf C.R η.R →
    (∀ i, Desingularization.LogRegularModels.IsUnitIn η.R (C.x i)) → 0 < r → IsInvariantUnderPolydisc η (fun _ => r) q → η.R = ⊤
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (q : SeriesAlgHom k K C.CoordinateIndex) (R : Subalgebra k K) (h : K) (m : ℝ), IsCoordinateBall k q C.coord C.isMonomialIndex →
    (∀ i, Desingularization.LogRegularModels.IsUnitIn η.R (C.x i)) → C.R ≤ R → IsPoint R → η.HasCenter R → h ∈ R → Desingularization.LogRegularModels.IsUnitIn η.R h → PreservesCoeffs (rescaleSeries (fun _ => h) q) R →
    0 < m → m < η.v h ^ 2 → ∃ η₁, IsGaussPointOfBall η q R m η₁ ∧ η₁.HasCenter R ∧ IsInvariantUnderPolydisc η₁ (fun _ => m) q ∧
      (∀ f ∈ R, f ≠ 0 → h / f ∈ R → η₁.v f = η.v f) ∧
      (IsLocalizationOf R η.R → ¬ IsInvariantUnderPolydisc η (fun _ => m) q → ∀ m', m < m' → ¬ IsInvariantUnderPolydisc η₁ (fun _ => m') q) ∧
      ∀ {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ), IsDeformation τ → IsInvariantUnderUnitPolydisc η τ → C.PreservesChart τ → IsInvariantUnderUnitPolydisc η₁ τ
  cmp : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [Finite σ'] (w : Desingularization.LogRegularModels.SeminormPoint k K) (q : SeriesAlgHom k K σ) (x : σ → K) (ε : σ → Bool) (q' : SeriesAlgHom k K σ')
    (R : Subalgebra k K) (h : K) (r r' : ℝ), IsCoordinateBall k q x ε → IsDeformation q' → w.HasCenter R → h ∈ R → Desingularization.LogRegularModels.IsUnitIn w.R h →
    (∀ i, x i ∈ R ∧ (ε i = true → h / x i ∈ R)) → PreservesCoeffs (rescaleSeries (fun _ => h) q') R → 0 ≤ r' → r ≤ 1 → r' ≤ r * w.v h ^ 2 →
    IsInvariantUnderPolydisc w (fun _ => r) q → IsInvariantUnderPolydisc w (fun _ => r') q'
  gauss : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {σ : Type} [Finite σ] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (b : Fin s) (η η₁ : Desingularization.LogRegularModels.SeminormPoint k K)
    (η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K') (q : SeriesAlgHom k K σ) (q' ψ : SeriesAlgHom k K' σ) (R : Subalgebra k K) (R' : Subalgebra k K'), IsPureTranscendentalExtension i v →
    (∀ a, 0 < c a) → IsGaussExtension i v c η η' → IsGaussExtension i v c η₁ η₁' → IsDeformation q → SpansFractionField R → R ≤ η.R → IsGaussPointOfBall η q R (c b) η₁ →
    ExtendsFixing i v q q' → (∀ f, ψ f = rescaleSeries (fun _ => v b) q' f) → η'.HasCenter R' → IsNoetherianRing R' → PreservesCoeffs ψ R' →
    ∀ f ∈ R', η₁'.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η' (ψ f)
  ballExt : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (η : Desingularization.LogRegularModels.SeminormPoint k K) (η' : Desingularization.LogRegularModels.SeminormPoint k K'), IsPureTranscendentalExtension i v →
    (∀ a, 0 < c a) → IsGaussExtension i v c η η' → η.R = ⊤ → IsInvariantUnderBall η → IsInvariantUnderBall η'
def PreservesNormalizationLocalizations : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) (A B y : Subalgebra k K), IsDeformation τ → A.FG → SpansFractionField A →
  IsLocalizationOf A B → PreservesCoeffs τ B → y ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization B) → PreservesCoeffs τ y

def DirectionHomogeneousWeights : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Fintype ι] (i : K →ₐ[k] K') (μ : ι → K') {η : Desingularization.LogRegularModels.SeminormPoint k K'} (C : LogCoordinateSystem η) (l : C.CoordinateIndex)
  (α : SeriesAlgHom k K' Unit) (e : ι → ℤ), IsPureTranscendentalExtension i μ → C.IsCoordinateTranslation l α → (∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = i g * ∏ b, μ b ^ n b) →
  (if C.isMonomialIndex l then e = 0 else ∃ g, C.coord l = i g * ∏ b, μ b ^ e b) →
  ∀ (f : K) (n : ι → ℤ) (a : Unit →₀ ℕ), ∃ g,
    coeff a (α (i f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a = i g * ∏ b, μ b ^ n b
def ScaledDirectionDictionary : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Kc KU KB : Type u} [Field Kc] [Algebra k Kc] [Field KU] [Algebra k KU] [Field KB] [Algebra k KB]
  {ι υ : Type} [Fintype ι] [DecidableEq ι] (ic : K →ₐ[k] Kc) (μ : ι → Kc) (κ : Kc →ₐ[k] KU) (w : υ → KU) (jc : Kc →ₐ[k] KB)
  (jU : KU →ₐ[k] KB) (αc : SeriesAlgHom k Kc Unit) (αU : SeriesAlgHom k KU Unit) (αB : SeriesAlgHom k KB Unit) (θ : ι → SeriesAlgHom k KU Unit) (e : ι → ℤ)
  (z : Subalgebra k KU) (M : Set KU) (u : KU), IsPureTranscendentalExtension ic μ → IsPureTranscendentalExtension κ w → (∀ f, jU (κ (ic f)) = jc (ic f)) → IsDeformation αc →
  (∀ (f : K) (n : ι → ℤ) (a : Unit →₀ ℕ), ∃ g,
    coeff a (αc (ic f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a = ic g * ∏ b, μ b ^ n b) →
  ExtendsFixing κ w αc αU → ExtendsFixing jc (Sum.elim (fun b => jU (κ (μ b))) fun a => jU (w a)) αc αB →
  (∀ b, (∀ f, θ b (κ (ic f)) = C (κ (ic f))) ∧ (∀ a, θ b (w a) = C (w a)) ∧
    (∀ b', θ b (κ (μ b')) = if b' = b then C (κ (μ b')) * (1 + X ()) else C (κ (μ b'))) ∧
    PreservesCoeffs (θ b) z ∧ ∀ m ∈ M, MapsToUnitMultiple z (θ b) m) →
  IsLocalSubalgebra z → u ∈ Set.range w → (∀ b, κ (μ b) ∈ M) → (∀ m ∈ M, m ≠ 0) →
  PreservesCoeffs (rescaleSeries (fun _ => u) αU) z → (∀ m ∈ M, MapsToUnitMultiple z (rescaleSeries (fun _ => u) αU) m) →
  let v := jU u * jc (∏ b, μ b ^ e b) / jU (κ (∏ b, μ b ^ e b));
  PreservesCoeffs (rescaleSeries (fun _ => v) αB) (z.map jU) ∧ (∀ m ∈ M, MapsToUnitMultiple (z.map jU) (rescaleSeries (fun _ => v) αB) (jU m)) ∧
  (∀ b, MapsToUnitMultiple (z.map jU) (rescaleSeries (fun _ => v) αB) (jc (μ b))) ∧
  (MovesVisibly z M (rescaleSeries (fun _ => u) αU) → MovesVisibly (z.map jU) (jU '' M ∪ Set.range fun b => jc (μ b)) (rescaleSeries (fun _ => v) αB))
end Desingularization.SemistableReduction.CubeTranslations
