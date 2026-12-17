import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
structure CentredPointData {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (R : Subalgebra vk.integer K)
    (P : List (LocalPresentation vk K)) (p : K) : Prop where
  pt : IsPoint R
  cen : η.HasCenter R
  loc : IsLocalizationOf R η.R
  p_mem : p ∈ nonunitsIn R
  p_unit : IsUnitIn η.R p
  vars : IsPurelyTranscendentalBy K₀.val χ
  exists_torus : ∀ i, ∃ q ∈ P, IsTorusPresentation K₀ χ i q
  fam : ∀ q ∈ P, ∃ S, IsFamilyAt η R S q
  keeps : ∀ q ∈ P, MapsCoeffsInto q.τ R ∧ ScalesByUnit R q.τ p
def LiesOverRegularRing {η : SeminormPoint vk K} (C : FramedSemistableRing η) (R : Subalgebra vk.integer K) (p : K) : Prop :=
  C.R ≤ R ∧ p ∈ C.R ∧ C.IsMonomial p ∧ (∃ n : ℕ, p ^ n / ((∏ i, C.x i) * ∏ j, C.x' j) ∈ C.R) ∧ ∃ (T : Set K) (j : K) (N : ℕ), T.Finite ∧ j ∈ C.R ∧ j ≠ 0 ∧ p ^ N / j ∈ R ∧
    (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ C.R) ∧ IsLocalizationOf (Algebra.adjoin vk.integer ((C.R : Set K) ∪ T)) R
def IsVariableTorus {K' : Type u} [Field K'] [Algebra k K'] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (b : Fin s)
    (τ : K' → MvPowerSeries Unit K') : Prop :=
  (∀ f, τ (i f) = C (i f)) ∧ ∀ b', τ (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b')
def CoordinateDirectionConclusion (η : SeminormPoint vk K) (R : Subalgebra vk.integer K) (P : List (LocalPresentation vk K)) (p : K) {Γ : Type} (σ : Γ → FramedSemistableRing η)
    (α : ∀ γ, (σ γ).CoordIndex → PowerSeriesHom vk K Unit) (gen : ∀ γ, (σ γ).CoordIndex → Prop) (D : ℝ) : Prop :=
  ∃ (s M : ℕ) (c : Fin s → ℝ) (ℓ : ∀ γ, (σ γ).CoordIndex → Fin s) (Fz : ∀ γ, (σ γ).CoordIndex → Prop) (B₀ : Set (Fin s)),
    (∀ b, 0 < c b ∧ c b < 1) ∧ (∀ b ∈ B₀, c b ≤ η.v p ^ M) ∧
    (∀ γ, ∃ l, gen γ l ∧ Fz γ l ∧ D * c (ℓ γ l) ≤ 1 ∧ ∀ l', ¬ Fz γ l' → D ^ 2 * c (ℓ γ l) ≤ c (ℓ γ l')) ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint vk K') (R' : Subalgebra vk.integer K')
      (E : Set K'), IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' → E.Finite → Set.range v ⊆ E →
      (∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t) →
      IsPoint R' → R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E))) → η'.HasCenter R' →
      (∀ b ∈ B₀, v b / i p ^ M ∈ R') →
      ∃ (T : Set K') (j : K') (C : FramedSemistableRing η'), T.Finite ∧ T ⊆ R' ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, (i p * ∏ t, v t) ^ n ∈ T) ∧
        C.R ∈ spec (normalizedBlowupChart R' T j) ∧ (∀ m ∈ C.R, m ∈ monomials (principalIdeal (i p * ∏ t, v t)) C.R ↔ C.IsMonomial m) ∧
        (∀ q ∈ P, ∀ τ' : PowerSeriesHom vk K' (Fin q.N), IsExtensionFixing i v q.τ τ' → MapsCoeffsInto τ' (span R' T) ∧ C.PreservesCoordinates τ') ∧
        (∀ b (τ' : PowerSeriesHom vk K' Unit), IsVariableTorus i v b τ' → MapsCoeffsInto τ' (span R' T) ∧ C.PreservesCoordinates τ') ∧
        (∀ γ l (α' : PowerSeriesHom vk K' Unit), IsExtensionFixing i v (α γ l) α' → C.PreservesCoordinates (rescaleBy (fun _ => v (ℓ γ l)) α') ∧
          (Fz γ l → MovesVisibly C.R {m | C.IsMonomial m} (rescaleBy (fun _ => v (ℓ γ l)) α'))) ∧
        C.s = 0
structure CoordinateDirectionData {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (R : Subalgebra vk.integer K)
    (P : List (LocalPresentation vk K)) (p : K) {Γ : Type} (σ : Γ → FramedSemistableRing η) (α : ∀ γ, (σ γ).CoordIndex → PowerSeriesHom vk K Unit)
    (gen : ∀ γ, (σ γ).CoordIndex → Prop) (D m : ℝ) (τ : FramedSemistableRing η) (q : PowerSeriesHom vk K τ.CoordIndex) : Prop where
  data : CentredPointData K₀ χ η R P p
  below : ∀ γ, LiesOverRegularRing (σ γ) R p
  axis : ∀ γ l, (σ γ).IsCoordinateTranslation l (α γ l)
  tor : ∀ γ l, ¬ gen γ l → (∀ f ∈ K₀, α γ l f = C f) ∧ ∀ i, ScalesByUnit (⊥ : Subalgebra vk.integer K) (α γ l) (χ i)
  D_ge : 1 ≤ D
  m_pos : 0 < m
  m_lt : m * D ^ 3 < 1
  wit : ∀ γ, ∃ l, ¬ IsInvariantUnderPolydisc η (fun _ => m) (α γ l)
  belowτ : LiesOverRegularRing τ R p
  ball : IsTranslationBall vk q τ.coord τ.isMultiplicative
  kept : ∀ q' ∈ P, τ.PreservesCoordinates q'.τ
  T_mem : ∀ q' ∈ P, q'.T ∈ R
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def DirectionConclusionOfBallInvariant (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (R : Subalgebra vk.integer K)
  (P : List (LocalPresentation vk K)) (p : K) (Γ : Type) [Finite Γ] (σ : Γ → FramedSemistableRing η) α gen (D m : ℝ) (τ : FramedSemistableRing η) (q : PowerSeriesHom vk K τ.CoordIndex),
  CoordinateDirectionData K₀ χ η R P p σ α gen D m τ q → Algebra.trdeg k K₀ ≤ n → (∃ r, 0 < r ∧ IsInvariantUnderPolydisc η (fun _ => r) q) →
  CoordinateDirectionConclusion η R P p σ α gen D
def DirectionConclusionOfNotBallInvariant (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (R : Subalgebra vk.integer K)
  (P : List (LocalPresentation vk K)) (p : K) (Γ : Type) [Finite Γ] (σ : Γ → FramedSemistableRing η) α gen (D m : ℝ) (τ : FramedSemistableRing η) (q : PowerSeriesHom vk K τ.CoordIndex),
  CoordinateDirectionData K₀ χ η R P p σ α gen D m τ q → Algebra.trdeg k K₀ ≤ n → (∀ r, 0 < r → ¬ IsInvariantUnderPolydisc η (fun _ => r) q) →
  CoordinateDirectionConclusion η R P p σ α gen D

structure BallGaussPointProperties : Prop where
  val : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (q : PowerSeriesHom vk K C.CoordIndex) (r : ℝ), IsTranslationBall vk q C.coord C.isMultiplicative → IsLocalizationOf C.R η.R →
    (∀ i, IsUnitIn η.R (C.x i)) → 0 < r → IsInvariantUnderPolydisc η (fun _ => r) q → η.R = ⊤
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (q : PowerSeriesHom vk K C.CoordIndex) (R : Subalgebra vk.integer K) (h : K) (m : ℝ), IsTranslationBall vk q C.coord C.isMultiplicative →
    (∀ i, IsUnitIn η.R (C.x i)) → C.R ≤ R → IsPoint R → η.HasCenter R → h ∈ R → IsUnitIn η.R h → MapsCoeffsInto (rescaleBy (fun _ => h) q) R →
    0 < m → m < η.v h ^ 2 → ∃ η₁, IsGaussPointOfBall η q R m η₁ ∧ η₁.HasCenter R ∧ IsInvariantUnderPolydisc η₁ (fun _ => m) q ∧
      (∀ f ∈ R, f ≠ 0 → h / f ∈ R → η₁.v f = η.v f) ∧
      (IsLocalizationOf R η.R → ¬ IsInvariantUnderPolydisc η (fun _ => m) q → ∀ m', m < m' → ¬ IsInvariantUnderPolydisc η₁ (fun _ => m') q) ∧
      ∀ {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ), IsDeformationMap τ → IsInvariantUnderUnitPolydisc η τ → C.PreservesCoordinates τ → IsInvariantUnderUnitPolydisc η₁ τ
  cmp : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [Finite σ'] (w : SeminormPoint vk K) (q : PowerSeriesHom vk K σ) (x : σ → K) (ε : σ → Bool) (q' : PowerSeriesHom vk K σ')
    (R : Subalgebra vk.integer K) (h : K) (r r' : ℝ), IsTranslationBall vk q x ε → IsDeformationMap q' → w.HasCenter R → h ∈ R → IsUnitIn w.R h →
    (∀ i, x i ∈ R ∧ (ε i = true → h / x i ∈ R)) → MapsCoeffsInto (rescaleBy (fun _ => h) q') R → 0 ≤ r' → r ≤ 1 → r' ≤ r * w.v h ^ 2 →
    IsInvariantUnderPolydisc w (fun _ => r) q → IsInvariantUnderPolydisc w (fun _ => r') q'
  gauss : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {σ : Type} [Finite σ] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (b : Fin s) (η η₁ : SeminormPoint vk K)
    (η' η₁' : SeminormPoint vk K') (q : PowerSeriesHom vk K σ) (q' ψ : PowerSeriesHom vk K' σ) (R : Subalgebra vk.integer K) (R' : Subalgebra vk.integer K'), IsPurelyTranscendentalBy i v →
    (∀ a, 0 < c a) → IsGaussExtension i v c η η' → IsGaussExtension i v c η₁ η₁' → IsDeformationMap q → IsFractionSubalgebra R → R ≤ η.R → IsGaussPointOfBall η q R (c b) η₁ →
    IsExtensionFixing i v q q' → (∀ f, ψ f = rescaleBy (fun _ => v b) q' f) → η'.HasCenter R' → MapsCoeffsInto ψ R' →
    ∀ f ∈ R', η₁'.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η' (ψ f)
  ballExt : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (η : SeminormPoint vk K) (η' : SeminormPoint vk K'), IsPurelyTranscendentalBy i v →
    (∀ a, 0 < c a) → IsGaussExtension i v c η η' → η.R = ⊤ → IsInvariantUnderEtaleBall η → IsInvariantUnderEtaleBall η'
def PreservesNormalizationLocalizations : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) (A B y : Subalgebra vk.integer K), IsDeformationMap τ → A.FG → IsFractionSubalgebra A →
  IsLocalizationOf A B → MapsCoeffsInto τ B → y ∈ spec (GlobalPrincipalization.normalization B) → MapsCoeffsInto τ y

def HasseOperatorsLowerWeights : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {ι : Type} [Fintype ι] (i : K →ₐ[k] K') (μ : ι → K') {η : SeminormPoint vk K'} (C : FramedSemistableRing η) (l : C.CoordIndex)
  (α : PowerSeriesHom vk K' Unit) (e : ι → ℤ), IsPurelyTranscendentalBy i μ → C.IsCoordinateTranslation l α → (∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = i g * ∏ b, μ b ^ n b) →
  (if C.isMultiplicative l then e = 0 else ∃ g, C.coord l = i g * ∏ b, μ b ^ e b) →
  ∀ (f : K) (n : ι → ℤ) (a : Unit →₀ ℕ), ∃ g,
    coeff a (α (i f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a = i g * ∏ b, μ b ^ n b
def HomogeneousShiftDictionary : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Kc KU KB : Type u} [Field Kc] [Algebra k Kc] [Field KU] [Algebra k KU] [Field KB] [Algebra k KB]
  {ι υ : Type} [Fintype ι] [DecidableEq ι] (ic : K →ₐ[k] Kc) (μ : ι → Kc) (κ : Kc →ₐ[k] KU) (w : υ → KU) (jc : Kc →ₐ[k] KB)
  (jU : KU →ₐ[k] KB) (αc : PowerSeriesHom vk Kc Unit) (αU : PowerSeriesHom vk KU Unit) (αB : PowerSeriesHom vk KB Unit) (θ : ι → PowerSeriesHom vk KU Unit) (e : ι → ℤ)
  (z : Subalgebra vk.integer KU) (M : Set KU) (u : KU), IsPurelyTranscendentalBy ic μ → IsPurelyTranscendentalBy κ w → (∀ f, jU (κ (ic f)) = jc (ic f)) → IsDeformationMap αc →
  (∀ (f : K) (n : ι → ℤ) (a : Unit →₀ ℕ), ∃ g,
    coeff a (αc (ic f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a = ic g * ∏ b, μ b ^ n b) →
  IsExtensionFixing κ w αc αU → IsExtensionFixing jc (Sum.elim (fun b => jU (κ (μ b))) fun a => jU (w a)) αc αB →
  (∀ b, (∀ f, θ b (κ (ic f)) = C (κ (ic f))) ∧ (∀ a, θ b (w a) = C (w a)) ∧
    (∀ b', θ b (κ (μ b')) = if b' = b then C (κ (μ b')) * (1 + X ()) else C (κ (μ b'))) ∧
    MapsCoeffsInto (θ b) z ∧ ∀ m ∈ M, ScalesByUnit z (θ b) m) →
  IsLocalSubalgebra z → u ∈ Set.range w → (∀ b, κ (μ b) ∈ M) → (∀ m ∈ M, m ≠ 0) →
  MapsCoeffsInto (rescaleBy (fun _ => u) αU) z → (∀ m ∈ M, ScalesByUnit z (rescaleBy (fun _ => u) αU) m) →
  let v := jU u * jc (∏ b, μ b ^ e b) / jU (κ (∏ b, μ b ^ e b));
  MapsCoeffsInto (rescaleBy (fun _ => v) αB) (z.map (jU.restrictScalars vk.integer)) ∧ (∀ m ∈ M, ScalesByUnit (z.map (jU.restrictScalars vk.integer)) (rescaleBy (fun _ => v) αB) (jU m)) ∧
  (∀ b, ScalesByUnit (z.map (jU.restrictScalars vk.integer)) (rescaleBy (fun _ => v) αB) (jc (μ b))) ∧
  (MovesVisibly z M (rescaleBy (fun _ => u) αU) → MovesVisibly (z.map (jU.restrictScalars vk.integer)) (jU '' M ∪ Set.range fun b => jc (μ b)) (rescaleBy (fun _ => v) αB))
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
