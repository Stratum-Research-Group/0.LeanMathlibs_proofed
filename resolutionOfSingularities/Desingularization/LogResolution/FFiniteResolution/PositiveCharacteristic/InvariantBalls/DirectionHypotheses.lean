import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
structure CentredPointData {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (R : Subalgebra k K)
    (P : List (LocalPresentation k K)) (p : K) : Prop where
  pt : IsPoint R
  cen : η.HasCenterOn R
  loc : IsLocalizationOf R η.R
  p_mem : p ∈ nonUnitsIn R
  p_unit : IsUnitIn η.R p
  vars : IsPureTranscendentalBy K₀.val χ
  exists_torus : ∀ i, ∃ q ∈ P, IsTorusFamily K₀ χ i q
  fam : ∀ q ∈ P, ∃ S, IsFamily η R S q
  keeps : ∀ q ∈ P, Preserves q.τ R ∧ IsUnitMultiple R q.τ p
def LiesOverRegularChart {η : SeminormPoint k K} (C : LogRegularLocalRing η) (R : Subalgebra k K) (p : K) : Prop :=
  C.R ≤ R ∧ p ∈ C.R ∧ C.IsMonomial p ∧ p / ∏ i, C.x i ∈ C.R ∧ ∃ (T : Set K) (j : K) (N : ℕ), T.Finite ∧ j ∈ C.R ∧ j ≠ 0 ∧ p ^ N / j ∈ R ∧
    (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ C.R) ∧ IsLocalizationOf (Algebra.adjoin k ((C.R : Set K) ∪ T)) R
def IsTorusOfVariable {K' : Type u} [Field K'] [Algebra k K'] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (b : Fin s)
    (τ : K' → MvPowerSeries Unit K') : Prop :=
  (∀ f, τ (i f) = C (i f)) ∧ ∀ b', τ (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b')
def DirectionConclusion (η : SeminormPoint k K) (R : Subalgebra k K) (P : List (LocalPresentation k K)) (p : K) {Γ : Type} (σ : Γ → LogRegularLocalRing η)
    (α : ∀ γ, (σ γ).CoordinateIndex → PowerSeriesHom k K Unit) (gen : ∀ γ, (σ γ).CoordinateIndex → Prop) (D : ℝ) : Prop :=
  ∃ (s M : ℕ) (c : Fin s → ℝ) (ℓ : ∀ γ, (σ γ).CoordinateIndex → Fin s) (Fz : ∀ γ, (σ γ).CoordinateIndex → Prop) (B₀ : Set (Fin s)),
    (∀ b, 0 < c b ∧ c b < 1) ∧ (∀ b ∈ B₀, c b ≤ η.v p ^ M) ∧
    (∀ γ, ∃ l, gen γ l ∧ Fz γ l ∧ D * c (ℓ γ l) ≤ 1 ∧ ∀ l', ¬ Fz γ l' → D ^ 2 * c (ℓ γ l) ≤ c (ℓ γ l')) ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint k K') (R' : Subalgebra k K')
      (E : Set K'), IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → E.Finite → Set.range v ⊆ E →
      (∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t) →
      IsPoint R' → R' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (i '' (R : Set K) ∪ E))) → η'.HasCenterOn R' →
      (∀ b ∈ B₀, v b / i p ^ M ∈ R') →
      ∃ (T : Set K') (j : K') (C : LogRegularLocalRing η'), T.Finite ∧ T ⊆ R' ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, (i p * ∏ t, v t) ^ n ∈ T) ∧
        C.R ∈ spec (normalizedBlowupChart R' T j) ∧ (∀ m ∈ C.R, m ∈ monomials (principalIdeal (i p * ∏ t, v t)) C.R ↔ C.IsMonomial m) ∧
        (∀ q ∈ P, ∀ τ' : PowerSeriesHom k K' (Fin q.N), IsExtensionFixing i v q.τ τ' → Preserves τ' (spanIn R' T) ∧ C.PreservesRingAndMonomials τ') ∧
        (∀ b (τ' : PowerSeriesHom k K' Unit), IsTorusOfVariable i v b τ' → Preserves τ' (spanIn R' T) ∧ C.PreservesRingAndMonomials τ') ∧
        ∀ γ l (α' : PowerSeriesHom k K' Unit), IsExtensionFixing i v (α γ l) α' → C.PreservesRingAndMonomials (rescaleFamily (fun _ => v (ℓ γ l)) α') ∧
          (Fz γ l → MovesVisibly C.R {m | C.IsMonomial m} (rescaleFamily (fun _ => v (ℓ γ l)) α'))
structure DirectionHypotheses {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (R : Subalgebra k K)
    (P : List (LocalPresentation k K)) (p : K) {Γ : Type} (σ : Γ → LogRegularLocalRing η) (α : ∀ γ, (σ γ).CoordinateIndex → PowerSeriesHom k K Unit)
    (gen : ∀ γ, (σ γ).CoordinateIndex → Prop) (D m : ℝ) (τ : LogRegularLocalRing η) (q : PowerSeriesHom k K τ.CoordinateIndex) : Prop where
  data : CentredPointData K₀ χ η R P p
  below : ∀ γ, LiesOverRegularChart (σ γ) R p
  axis : ∀ γ l, (σ γ).IsCoordinateTranslation l (α γ l)
  tor : ∀ γ l, ¬ gen γ l → (∀ f ∈ K₀, α γ l f = C f) ∧ ∀ i, IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) (α γ l) (χ i)
  D_ge : 1 ≤ D
  m_pos : 0 < m
  m_lt : m * D ^ 3 < 1
  wit : ∀ γ, ∃ l, ¬ IsInvariantUnderPolydisc η (fun _ => m) (α γ l)
  belowτ : LiesOverRegularChart τ R p
  ball : IsTranslationBall k q τ.coord τ.isLogCoord
  kept : ∀ q' ∈ P, τ.PreservesRingAndMonomials q'.τ
  T_mem : ∀ q' ∈ P, q'.T ∈ R
end
variable (k : Type u) [Field k]

def DirectionConclusionOfBallInvariant (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (R : Subalgebra k K)
  (P : List (LocalPresentation k K)) (p : K) (Γ : Type) [Finite Γ] (σ : Γ → LogRegularLocalRing η) α gen (D m : ℝ) (τ : LogRegularLocalRing η) (q : PowerSeriesHom k K τ.CoordinateIndex),
  DirectionHypotheses K₀ χ η R P p σ α gen D m τ q → Algebra.trdeg k K₀ ≤ n → (η.R = ⊤ ∧ IsInvariantUnderEtaleBall η) →
  DirectionConclusion η R P p σ α gen D

def KeepsNormalizationOfKeeps : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) (A B y : Subalgebra k K), IsConstantCoeffSection τ → A.FG → IsFractionSubalgebra A →
  IsLocalizationOf A B → Preserves τ B → y ∈ spec (GlobalPresentations.normalization B) → Preserves τ y

def HasseOperatorsLowerWeight : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Fintype ι] (i : K →ₐ[k] K') (μ : ι → K') {η : SeminormPoint k K'} (C : LogRegularLocalRing η) (l : C.CoordinateIndex)
  (α : PowerSeriesHom k K' Unit) (e : ι → ℤ), IsPureTranscendentalBy i μ → C.IsCoordinateTranslation l α → (∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = i g * ∏ b, μ b ^ n b) →
  (if C.isLogCoord l then e = 0 else ∃ g, C.coord l = i g * ∏ b, μ b ^ e b) →
  ∀ (f : K) (n : ι → ℤ) (a : Unit →₀ ℕ), ∃ g,
    coeff a (α (i f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a = i g * ∏ b, μ b ^ n b
def ScaledDirectionTransfers : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Kc KU KB : Type u} [Field Kc] [Algebra k Kc] [Field KU] [Algebra k KU] [Field KB] [Algebra k KB]
  {ι υ : Type} [Fintype ι] [DecidableEq ι] (ic : K →ₐ[k] Kc) (μ : ι → Kc) (κ : Kc →ₐ[k] KU) (w : υ → KU) (jc : Kc →ₐ[k] KB)
  (jU : KU →ₐ[k] KB) (αc : PowerSeriesHom k Kc Unit) (αU : PowerSeriesHom k KU Unit) (αB : PowerSeriesHom k KB Unit) (θ : ι → PowerSeriesHom k KU Unit) (e : ι → ℤ)
  (z : Subalgebra k KU) (M : Set KU) (u : KU), IsPureTranscendentalBy ic μ → IsPureTranscendentalBy κ w → (∀ f, jU (κ (ic f)) = jc (ic f)) → IsConstantCoeffSection αc →
  (∀ (f : K) (n : ι → ℤ) (a : Unit →₀ ℕ), ∃ g,
    coeff a (αc (ic f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a = ic g * ∏ b, μ b ^ n b) →
  IsExtensionFixing κ w αc αU → IsExtensionFixing jc (Sum.elim (fun b => jU (κ (μ b))) fun a => jU (w a)) αc αB →
  (∀ b, (∀ f, θ b (κ (ic f)) = C (κ (ic f))) ∧ (∀ a, θ b (w a) = C (w a)) ∧
    (∀ b', θ b (κ (μ b')) = if b' = b then C (κ (μ b')) * (1 + X ()) else C (κ (μ b'))) ∧
    Preserves (θ b) z ∧ ∀ m ∈ M, IsUnitMultiple z (θ b) m) →
  IsLocalSubalgebra z → u ∈ Set.range w → (∀ b, κ (μ b) ∈ M) → (∀ m ∈ M, m ≠ 0) →
  Preserves (rescaleFamily (fun _ => u) αU) z → (∀ m ∈ M, IsUnitMultiple z (rescaleFamily (fun _ => u) αU) m) →
  let v := jU u * jc (∏ b, μ b ^ e b) / jU (κ (∏ b, μ b ^ e b));
  Preserves (rescaleFamily (fun _ => v) αB) (z.map jU) ∧ (∀ m ∈ M, IsUnitMultiple (z.map jU) (rescaleFamily (fun _ => v) αB) (jU m)) ∧
  (∀ b, IsUnitMultiple (z.map jU) (rescaleFamily (fun _ => v) αB) (jc (μ b))) ∧
  (MovesVisibly z M (rescaleFamily (fun _ => u) αU) → MovesVisibly (z.map jU) (jU '' M ∪ Set.range fun b => jc (μ b)) (rescaleFamily (fun _ => v) αB))
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
