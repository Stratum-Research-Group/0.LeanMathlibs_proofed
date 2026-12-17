import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.BallsAndCoordinates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]

structure WeightedBoundProperties : Prop where
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ ρ' : σ → ℝ} {F : MvPowerSeries σ K} {t t' : ℝ},
    IsBoundedOnPolydisc w ρ F t → (∀ i, 0 ≤ ρ' i ∧ ρ' i ≤ ρ i) → t ≤ t' → IsBoundedOnPolydisc w ρ' F t'
  nonneg : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ},
    IsBoundedOnPolydisc w ρ F t → w.v (constantCoeff F) ≤ t ∧ 0 ≤ t
  const : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ}, (∀ i, 0 ≤ ρ i) →
    (∀ f ∈ w.R, IsBoundedOnPolydisc w ρ (C f) (w.v f)) ∧ ∀ i, IsBoundedOnPolydisc w ρ (X i) (ρ i)
  add : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F t → IsBoundedOnPolydisc w ρ G t → IsBoundedOnPolydisc w ρ (F + G) t ∧ IsBoundedOnPolydisc w ρ (F - G) t
  mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {s t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F s → IsBoundedOnPolydisc w ρ G t → IsBoundedOnPolydisc w ρ (F * G) (s * t)
  cancel : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {s s' t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F s → IsBoundedOnPolydisc w ρ G s' → IsBoundedOnPolydisc w ρ (F * G) t → ∀ d e,
    w.v (coeff d F) * radiusPow ρ d * (w.v (coeff e G) * radiusPow ρ e) ≤ t
  inv : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K}, (∀ i, 0 ≤ ρ i) →
    Desingularization.LogRegularModels.IsUnitIn w.R (constantCoeff F) → IsBoundedOnPolydisc w ρ F (w.v (constantCoeff F)) → IsBoundedOnPolydisc w ρ F⁻¹ (w.v (constantCoeff F))⁻¹
  subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {F : MvPowerSeries σ K}
    {c : σ → MvPowerSeries σ' K} {t : ℝ}, (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ ρ' i) → IsBoundedOnPolydisc w ρ F t →
    (∀ i, constantCoeff (c i) = 0 ∧ IsBoundedOnPolydisc w ρ' (c i) (ρ i)) → IsBoundedOnPolydisc w ρ' (subst c F) t
  dbl_iff : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K) {f : K} {t : ℝ}, IsBoundedOnPolydisc w (Sum.elim ρ ρ') (compExpand τ₁ τ₂ f) t ↔
    ∀ d e, coeff d (τ₁ (coeff e (τ₂ f))) ∈ w.R ∧ w.v (coeff d (τ₁ (coeff e (τ₂ f)))) * radiusPow ρ d * radiusPow ρ' e ≤ t
  doubleSeries_of_preservesRadius : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {τ₁ : K → MvPowerSeries σ K}
    {τ₂ : K → MvPowerSeries σ' K} {f : K} {t : ℝ}, (∀ i, 0 ≤ ρ' i) → IsInvariantUnderPolydisc w ρ τ₁ → IsBoundedOnPolydisc w ρ' (τ₂ f) t →
    IsBoundedOnPolydisc w (Sum.elim ρ ρ') (compExpand τ₁ τ₂ f) t
  invariant_word : ∀ {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} (l : List (LocalPresentation k K)), (∀ p ∈ l, IsInvariantUnderUnitPolydisc w p.τ) → IsInvariantUnderUnitPolydisc w (composeList l).τ
  schwarz : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {F : MvPowerSeries (σ ⊕ σ') K} {t c : ℝ},
    (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ ρ' i) → 0 ≤ c → c ≤ 1 → IsBoundedOnPolydisc w (Sum.elim ρ ρ') F t →
    (∀ d, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d F = 0) →
    IsBoundedOnPolydisc w (Sum.elim ρ fun i => c * ρ' i) F (c * t)
  integral : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {s : ℝ}
    (P : Polynomial (MvPowerSeries σ K)), (∀ i, 0 ≤ ρ i) → IsBoundedOnPolydisc w ρ F s → P.Monic → (∀ i, IsBoundedOnPolydisc w ρ (P.coeff i) 1) →
    P.eval F = 0 → IsBoundedOnPolydisc w ρ F 1
  frac : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} (τ : SeriesAlgHom k K σ) {A : Subalgebra k K}, (∀ i, 0 ≤ ρ i) → IsDeformation τ →
    IsLocalizationOf A w.R → (∀ f ∈ A, IsBoundedOnPolydisc w ρ (τ f) (w.v f)) → IsInvariantUnderPolydisc w ρ τ
  scl_iff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {v : σ → K} {t : ℝ},
    (∀ i, Desingularization.LogRegularModels.IsUnitIn w.R (v i)) → (IsBoundedOnPolydisc w ρ (rescale v F) t ↔ IsBoundedOnPolydisc w (fun i => w.v (v i) * ρ i) F t)
  exists_deformation_eq_rescale : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) (v : σ → K), IsDeformation τ → ∃ τ' : SeriesAlgHom k K σ, IsDeformation τ' ∧ ∀ f, τ' f = rescaleSeries v τ f
  rp_const : ∀ {σ : Type} (r : ℝ) (d : σ →₀ ℕ), radiusPow (fun _ => r) d = r ^ Finsupp.degree d
  gauss_iff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {F : MvPowerSeries σ K} {s t : ℝ}, IsBoundedOnPolydisc w (fun _ => 1) F s →
    (Desingularization.SemistableReduction.BallPresentations.gaussNorm w F ≤ t ↔ IsBoundedOnPolydisc w (fun _ => 1) F t)
  keeps : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K}, w.HasCenter R →
    (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) → HasCoeffsIn R F → IsBoundedOnPolydisc w ρ F 1

structure BoundednessLiftsToBlowup : Prop where
  up : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} (τ : SeriesAlgHom k K σ) {S y : Subalgebra k K} {T : Set K} {j : K},
    (∀ i, 0 ≤ ρ i) → IsDeformation τ → IsNormal S → S ≤ w.R → T ⊆ S → j ∈ T → Desingularization.LogRegularModels.IsUnitIn w.R j → (∀ f ∈ S, IsBoundedOnPolydisc w ρ (τ f) 1) →
    (∀ f ∈ T, IsBoundedOnPolydisc w ρ (τ f) (w.v j)) → y ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart S T j) → w.HasCenter y → ∀ f ∈ y, IsBoundedOnPolydisc w ρ (τ f) 1
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} (τ : SeriesAlgHom k K σ) {y : Subalgebra k K} {p m : K},
    (∀ i, 0 ≤ ρ i) → IsDeformation τ → y ≤ w.R → (∀ f ∈ y, IsBoundedOnPolydisc w ρ (τ f) 1) → p ∈ y → Desingularization.LogRegularModels.IsUnitIn w.R p → IsBoundedOnPolydisc w ρ (τ p) (w.v p) →
    m ∈ y → p ∈ Desingularization.LogRegularModels.radical y {m} → IsBoundedOnPolydisc w ρ (τ m) (w.v m)

def PreservesCoeffsDescendsToSpecialization : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) (S z ξ : Subalgebra k K) (p : K), IsDeformation τ → IsLocalSubalgebra z → S ≤ z → z ≤ ξ →
  p ∈ z → p ≠ 0 → (∀ f ∈ ξ, ∀ n : ℕ, p ^ n * f ∈ z → f ∈ z) → (∀ f ∈ S, ∀ d, ∃ n : ℕ, p ^ n * coeff d (τ f) ∈ z) →
  (∀ f ∈ z, ∃ b ∈ S, b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) z ∧ f * b ∈ S) → PreservesCoeffs τ ξ → (∀ b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) z, MapsToUnitMultiple ξ τ b) →
  PreservesCoeffs τ z ∧ ∀ b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) z, MapsToUnitMultiple z τ b

def ChartComesFromInvariantBlowup : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η η₁ : Desingularization.LogRegularModels.SeminormPoint k K) (R₀ : Subalgebra k K) (P : List (LocalPresentation k K)) (φ : LocalPresentation k K) (C : LogCoordinateSystem η₁) (p : K),
  IsPoint R₀ → η.HasCenter R₀ → Desingularization.LogRegularModels.IsUnitIn η.R p → (∀ f ∈ η.R, ∃ b ∈ R₀, Desingularization.LogRegularModels.IsUnitIn η.R b ∧ f * b ∈ R₀) → φ ∈ P →
  (∀ q ∈ P, PreservesCoeffs q.τ R₀ ∧ MapsToUnitMultiple R₀ q.τ p ∧ C.PreservesChart q.τ) →
  η₁.R = ⊤ → (∀ f ∈ R₀, η₁.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (φ.τ f)) → C.HasMonomialDenominators R₀ → p ∈ R₀ → C.IsMonomial p → p / ∏ i, C.x i ∈ C.R →
  ∃ (T : Set K) (s z : Subalgebra k K) (j : K) (C' : LogCoordinateSystem η), T.Finite ∧ T ⊆ R₀ ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, p ^ n ∈ T) ∧
    (∀ q ∈ P, PreservesCoeffs q.τ (Desingularization.LogRegularModels.spanIn R₀ T)) ∧ s = normalizedBlowupChart R₀ T j ∧ z ∈ Desingularization.LogRegularModels.spec s ∧ C'.R = z ∧ C.R ∈ Desingularization.LogRegularModels.spec z ∧ IsGenericTranslate φ.τ z C.R ∧
    (∀ q ∈ P, C'.PreservesChart q.τ) ∧ C'.HasMonomialDenominators R₀ ∧ (∃ h : C'.r = C.r, ∀ i, Desingularization.LogRegularModels.IsUnitIn C.R (C'.x i / C.x (Fin.cast h i))) ∧
    (∀ f ∈ C.R, ∀ n : ℕ, p ^ n * f ∈ z → f ∈ z) ∧ (∀ m ∈ z, m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) z ↔ C'.IsMonomial m)

structure RegularChartLogCoordCorrespondence : Prop where
  toLog : ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (πR : Set K), Desingularization.LogRegularModels.radical C.R πR = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} →
    ∃ (L : Desingularization.LogRegularModels.LogCoordinates C.R πR) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d), (∀ a, a ∈ L.Q ↔ ∀ i, 0 ≤ a i) ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧ ∀ i, L.W i = C.W (Fin.cast hd i)
  ofLog : ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} {πR : Set K} (L : Desingularization.LogRegularModels.LogCoordinates R πR), IsPoint R → η.HasCenter R →
    (∀ a, a ∈ L.Q ↔ ∀ i, 0 ≤ a i) → ∃ (C : LogCoordinateSystem η) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d), C.R = R ∧
      Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {∏ i, C.x i} ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧ ∀ i, L.W i = C.W (Fin.cast hd i)
  mon : ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η), (∀ i, C.x i ∈ Desingularization.LogRegularModels.nonUnits C.R) ∧
    (∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ Desingularization.LogRegularModels.monomials (principalIdeal (∏ i, C.x i)) C.R) ∧
    (∀ i, ∀ f ∈ C.R, ∀ g ∈ C.R, f * g / C.x i ∈ C.R → f / C.x i ∈ C.R ∨ g / C.x i ∈ C.R) ∧
    (∀ f g, C.IsMonomial f → C.IsMonomial g → C.IsMonomial (f * g) ∧ C.IsMonomial f⁻¹ ∧ f ≠ 0) ∧
    ∀ {σ : Type} (τ : SeriesAlgHom k K σ), IsDeformation τ → C.PreservesChart τ → ∀ f, C.IsMonomial f → MapsToUnitMultiple C.R τ f
  ball : ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η), (∃ q : SeriesAlgHom k K C.CoordinateIndex, IsCoordinateBall k q C.coord C.isMonomialIndex ∧ C.PreservesChart q) ∧
    (∀ l, ∃ α : SeriesAlgHom k K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesChart α) ∧
    ∃ A h, A.FG ∧ C.R ∈ Desingularization.LogRegularModels.spec A ∧ IsStandardEtale C.coord A h ∧ Desingularization.LogRegularModels.IsUnitIn C.R h
  adj : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (C : LogCoordinateSystem η) (i : K →ₐ[k] K') {s : ℕ}
    (v : Fin s → K'), IsPureTranscendentalExtension i v → IsRestriction i η' η → (∀ a, Desingularization.LogRegularModels.IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) →
    ∃ (C' : LogCoordinateSystem η') (hr : C'.r = C.r + s) (hc : C'.c = C.c) (hd : C'.d = C.d),
      IsLocalizationOf (Algebra.adjoin k (i '' (C.R : Set K) ∪ Set.range v)) C'.R ∧
      (∀ a, C'.x a = Fin.append (fun b => i (C.x b)) v (Fin.cast hr a)) ∧
      (∀ a, C'.y a = i (C.y (Fin.cast hc a))) ∧ ∀ a, C'.W a = i (C.W (Fin.cast hd a))

def BallIsProductOfAxes : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] [DecidableEq σ] (q : SeriesAlgHom k K σ) (x : σ → K) (ε : σ → Bool) (α : σ → SeriesAlgHom k K Unit),
  IsCoordinateBall k q x ε → (∀ l, IsDeformation (α l) ∧ ∀ i, α l (x i) = if i = l then
    (if ε i then C (x i) * (1 + X ()) else C (x i) + X ()) else C (x i)) →
  (∀ l f (a : ℕ), coeff (Finsupp.single l a) (q f) = coeff (Finsupp.single () a) (α l f)) ∧
  (∀ (w : Desingularization.LogRegularModels.SeminormPoint k K) (ρ : σ → ℝ), (∀ l, 0 ≤ ρ l) → (∀ l, IsInvariantUnderPolydisc w (fun _ => ρ l) (α l)) → IsInvariantUnderPolydisc w ρ q) ∧
  ∀ (y : Subalgebra k K) (M : Set K) (v : K) (vl : σ → K), v ∈ M → v ≠ 0 → (∀ l, vl l ≠ 0 ∧ v / vl l ∈ y) →
    (∀ l, PreservesCoeffs (rescaleSeries (fun _ => vl l) (α l)) y ∧ ∀ m ∈ M, MapsToUnitMultiple y (rescaleSeries (fun _ => vl l) (α l)) m) →
    PreservesCoeffs (rescaleSeries (fun _ => v) q) y ∧ ∀ m ∈ M, MapsToUnitMultiple y (rescaleSeries (fun _ => v) q) m

def VisibilityDescendsToSpecialization : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [Finite σ'] (q φ : SeriesAlgHom k K σ) (α₀ α : SeriesAlgHom k K σ') (x : σ → K) (ε : σ → Bool)
    {ι : Type} (v : ι → K) (Rs z ξ : Subalgebra k K) (M : Set K) (h u u' : K),
  IsDeformation q → IsDeformation α₀ → IsSeparablyGenerated k (Sum.elim x v) → TranslatesCoords q x ε X 1 → (∀ a, q (v a) = C (v a) ∧ α₀ (v a) = C (v a)) →
  (∀ i, x i ∈ Rs ∧ (ε i = true → x i ≠ 0 ∧ h / x i ∈ Rs)) → h ∈ Rs → h ≠ 0 →
  PreservesCoeffs (rescaleSeries (fun _ => h) q) Rs → PreservesCoeffs (rescaleSeries (fun _ => h) α₀) Rs → MapsToUnitMultiple Rs (rescaleSeries (fun _ => h) q) h →
  q u = C u → q u' = C u' → α₀ u = C u → α₀ u' = C u' → u ≠ 0 →
  (∀ f, φ f = rescaleSeries (fun _ => u) q f) → (∀ f, α f = rescaleSeries (fun _ => u') α₀ f) →
  IsPoint z → Rs ≤ z → u / h ∈ Desingularization.LogRegularModels.nonUnits z → u' / h ^ 4 ∈ Desingularization.LogRegularModels.nonUnits z → PreservesCoeffs φ z → PreservesCoeffs α z → IsGenericTranslate φ z ξ →
  (∀ m ∈ M, m ≠ 0 ∧ MapsToUnitMultiple z φ m ∧ MapsToUnitMultiple z α m) → ∀ M' : Set K, (∀ m' ∈ M', ∃ m ∈ M, Desingularization.LogRegularModels.IsUnitIn ξ (m' / m)) →
  MovesVisibly ξ M' α → MovesVisibly z M α
end Desingularization.SemistableReduction.CubeTranslations
