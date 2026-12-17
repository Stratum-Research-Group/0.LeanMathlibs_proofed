import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PolydiscInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]

structure GaussBoundRules : Prop where
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {ρ ρ' : σ → ℝ} {F : MvPowerSeries σ K} {t t' : ℝ},
    IsBoundedOnPolydisc w ρ F t → (∀ i, 0 ≤ ρ' i ∧ ρ' i ≤ ρ i) → t ≤ t' → IsBoundedOnPolydisc w ρ' F t'
  nonneg : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ},
    IsBoundedOnPolydisc w ρ F t → w.v (constantCoeff F) ≤ t ∧ 0 ≤ t
  const : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {ρ : σ → ℝ}, (∀ i, 0 ≤ ρ i) →
    (∀ f ∈ w.R, IsBoundedOnPolydisc w ρ (C f) (w.v f)) ∧ ∀ i, IsBoundedOnPolydisc w ρ (X i) (ρ i)
  add : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F t → IsBoundedOnPolydisc w ρ G t → IsBoundedOnPolydisc w ρ (F + G) t ∧ IsBoundedOnPolydisc w ρ (F - G) t
  mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {s t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F s → IsBoundedOnPolydisc w ρ G t → IsBoundedOnPolydisc w ρ (F * G) (s * t)
  cancel : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint k K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {s s' t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F s → IsBoundedOnPolydisc w ρ G s' → IsBoundedOnPolydisc w ρ (F * G) t → ∀ d e,
    w.v (coeff d F) * radiusPow ρ d * (w.v (coeff e G) * radiusPow ρ e) ≤ t
  inv : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K}, (∀ i, 0 ≤ ρ i) →
    IsUnitIn w.R (constantCoeff F) → IsBoundedOnPolydisc w ρ F (w.v (constantCoeff F)) → IsBoundedOnPolydisc w ρ F⁻¹ (w.v (constantCoeff F))⁻¹
  subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {w : SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {F : MvPowerSeries σ K}
    {c : σ → MvPowerSeries σ' K} {t : ℝ}, (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ ρ' i) → IsBoundedOnPolydisc w ρ F t →
    (∀ i, constantCoeff (c i) = 0 ∧ IsBoundedOnPolydisc w ρ' (c i) (ρ i)) → IsBoundedOnPolydisc w ρ' (subst c F) t
  dbl_iff : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K) {f : K} {t : ℝ}, IsBoundedOnPolydisc w (Sum.elim ρ ρ') (compExpansion τ₁ τ₂ f) t ↔
    ∀ d e, coeff d (τ₁ (coeff e (τ₂ f))) ∈ w.R ∧ w.v (coeff d (τ₁ (coeff e (τ₂ f)))) * radiusPow ρ d * radiusPow ρ' e ≤ t
  double_of_fixes : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {τ₁ : K → MvPowerSeries σ K}
    {τ₂ : K → MvPowerSeries σ' K} {f : K} {t : ℝ}, (∀ i, 0 ≤ ρ' i) → IsInvariantUnderPolydisc w ρ τ₁ → IsBoundedOnPolydisc w ρ' (τ₂ f) t →
    IsBoundedOnPolydisc w (Sum.elim ρ ρ') (compExpansion τ₁ τ₂ f) t
  word_fixes : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} (l : List (LocalPresentation k K)), (∀ p ∈ l, IsInvariantUnderUnitPolydisc w p.τ) → IsInvariantUnderUnitPolydisc w (wordExpansion l).τ
  schwarz : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {F : MvPowerSeries (σ ⊕ σ') K} {t c : ℝ},
    (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ ρ' i) → 0 ≤ c → c ≤ 1 → IsBoundedOnPolydisc w (Sum.elim ρ ρ') F t →
    (∀ d, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d F = 0) →
    IsBoundedOnPolydisc w (Sum.elim ρ fun i => c * ρ' i) F (c * t)
  integral : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {s : ℝ}
    (P : Polynomial (MvPowerSeries σ K)), (∀ i, 0 ≤ ρ i) → IsBoundedOnPolydisc w ρ F s → P.Monic → (∀ i, IsBoundedOnPolydisc w ρ (P.coeff i) 1) →
    P.eval F = 0 → IsBoundedOnPolydisc w ρ F 1
  frac : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} (τ : PowerSeriesHom k K σ) {A : Subalgebra k K}, (∀ i, 0 ≤ ρ i) → IsConstantCoeffSection τ →
    IsLocalizationOf A w.R → (∀ f ∈ A, IsBoundedOnPolydisc w ρ (τ f) (w.v f)) → IsInvariantUnderPolydisc w ρ τ
  scl_iff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {v : σ → K} {t : ℝ},
    (∀ i, IsUnitIn w.R (v i)) → (IsBoundedOnPolydisc w ρ (rescale v F) t ↔ IsBoundedOnPolydisc w (fun i => w.v (v i) * ρ i) F t)
  exists_deformation_eq_rescale : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) (v : σ → K), IsConstantCoeffSection τ → ∃ τ' : PowerSeriesHom k K σ, IsConstantCoeffSection τ' ∧ ∀ f, τ' f = rescaleFamily v τ f
  rp_const : ∀ {σ : Type} (r : ℝ) (d : σ →₀ ℕ), radiusPow (fun _ => r) d = r ^ Finsupp.degree d
  gauss_iff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {F : MvPowerSeries σ K} {s t : ℝ}, IsBoundedOnPolydisc w (fun _ => 1) F s →
    (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F ≤ t ↔ IsBoundedOnPolydisc w (fun _ => 1) F t)
  keeps : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint k K} {R : Subalgebra k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K}, w.HasCenterOn R →
    (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) → HasCoeffsIn R F → IsBoundedOnPolydisc w ρ F 1

structure BoundedPassesToBlowup : Prop where
  up : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint k K} {ρ : σ → ℝ} (τ : PowerSeriesHom k K σ) {S y : Subalgebra k K} {T : Set K} {j : K},
    (∀ i, 0 ≤ ρ i) → IsConstantCoeffSection τ → IsNormal S → S ≤ w.R → T ⊆ S → j ∈ T → IsUnitIn w.R j → (∀ f ∈ S, IsBoundedOnPolydisc w ρ (τ f) 1) →
    (∀ f ∈ T, IsBoundedOnPolydisc w ρ (τ f) (w.v j)) → y ∈ spec (normalizedBlowupChart S T j) → w.HasCenterOn y → ∀ f ∈ y, IsBoundedOnPolydisc w ρ (τ f) 1
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint k K} {ρ : σ → ℝ} (τ : PowerSeriesHom k K σ) {y : Subalgebra k K} {p m : K},
    (∀ i, 0 ≤ ρ i) → IsConstantCoeffSection τ → y ≤ w.R → (∀ f ∈ y, IsBoundedOnPolydisc w ρ (τ f) 1) → p ∈ y → IsUnitIn w.R p → IsBoundedOnPolydisc w ρ (τ p) (w.v p) →
    m ∈ y → p ∈ radicalIn y {m} → IsBoundedOnPolydisc w ρ (τ m) (w.v m)

def ChartFromBlowup : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η η₁ : SeminormPoint k K) (R₀ : Subalgebra k K) (P : List (LocalPresentation k K)) (φ : LocalPresentation k K) (C : LogRegularLocalRing η₁) (p : K),
  IsPoint R₀ → η.HasCenterOn R₀ → IsUnitIn η.R p → (∀ f ∈ η.R, ∃ b ∈ R₀, IsUnitIn η.R b ∧ f * b ∈ R₀) → φ ∈ P →
  (∀ q ∈ P, Preserves q.τ R₀ ∧ IsUnitMultiple R₀ q.τ p ∧ C.PreservesRingAndMonomials q.τ) →
  η₁.R = ⊤ → (∀ f ∈ R₀, η₁.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ f)) → C.HasMonomialDenominators R₀ → p ∈ R₀ → C.IsMonomial p → p / ∏ i, C.x i ∈ C.R →
  ∃ (T : Set K) (s z : Subalgebra k K) (j : K) (C' : LogRegularLocalRing η), T.Finite ∧ T ⊆ R₀ ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, p ^ n ∈ T) ∧
    (∀ q ∈ P, Preserves q.τ (spanIn R₀ T)) ∧ s = normalizedBlowupChart R₀ T j ∧ z ∈ spec s ∧ C'.R = z ∧ C.R ∈ spec z ∧ IsGenericTranslate φ.τ z C.R ∧
    (∀ q ∈ P, C'.PreservesRingAndMonomials q.τ) ∧ C'.HasMonomialDenominators R₀ ∧ (∃ h : C'.r = C.r, ∀ i, IsUnitIn C.R (C'.x i / C.x (Fin.cast h i))) ∧
    (∀ f ∈ C.R, ∀ n : ℕ, p ^ n * f ∈ z → f ∈ z) ∧ (∀ m ∈ z, m ∈ monomials (principalIdeal p) z ↔ C'.IsMonomial m)

structure RegularChartLogCoord : Prop where
  toLog : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η) (πR : Set K), radicalIn C.R πR = radicalIn C.R {∏ i, C.x i} →
    ∃ (L : LogCoordinates C.R πR) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d), (∀ a, a ∈ L.Q ↔ ∀ i, 0 ≤ a i) ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧ ∀ i, L.W i = C.W (Fin.cast hd i)
  ofLog : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} {R : Subalgebra k K} {πR : Set K} (L : LogCoordinates R πR), IsPoint R → η.HasCenterOn R →
    (∀ a, a ∈ L.Q ↔ ∀ i, 0 ≤ a i) → ∃ (C : LogRegularLocalRing η) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d), C.R = R ∧
      radicalIn R πR = radicalIn R {∏ i, C.x i} ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧ ∀ i, L.W i = C.W (Fin.cast hd i)
  mon : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η), (∀ i, C.x i ∈ nonUnitsIn C.R) ∧
    (∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ monomials (principalIdeal (∏ i, C.x i)) C.R) ∧
    (∀ i, ∀ f ∈ C.R, ∀ g ∈ C.R, f * g / C.x i ∈ C.R → f / C.x i ∈ C.R ∨ g / C.x i ∈ C.R) ∧
    (∀ f g, C.IsMonomial f → C.IsMonomial g → C.IsMonomial (f * g) ∧ C.IsMonomial f⁻¹ ∧ f ≠ 0) ∧
    ∀ {σ : Type} (τ : PowerSeriesHom k K σ), IsConstantCoeffSection τ → C.PreservesRingAndMonomials τ → ∀ f, C.IsMonomial f → IsUnitMultiple C.R τ f
  ball : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η), (∃ q : PowerSeriesHom k K C.CoordinateIndex, IsTranslationBall k q C.coord C.isLogCoord ∧ C.PreservesRingAndMonomials q) ∧
    (∀ l, ∃ α : PowerSeriesHom k K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesRingAndMonomials α) ∧
    ∃ A h, A.FG ∧ C.R ∈ spec A ∧ IsInPowerConductor C.coord A h ∧ IsUnitIn C.R h
  adj : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {η : SeminormPoint k K} {η' : SeminormPoint k K'} (C : LogRegularLocalRing η) (i : K →ₐ[k] K') {s : ℕ}
    (v : Fin s → K'), IsPureTranscendentalBy i v → IsRestriction i η' η → (∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) →
    ∃ (C' : LogRegularLocalRing η') (hr : C'.r = C.r + s) (hc : C'.c = C.c) (hd : C'.d = C.d),
      IsLocalizationOf (Algebra.adjoin k (i '' (C.R : Set K) ∪ Set.range v)) C'.R ∧
      (∀ a, C'.x a = Fin.append (fun b => i (C.x b)) v (Fin.cast hr a)) ∧
      (∀ a, C'.y a = i (C.y (Fin.cast hc a))) ∧ ∀ a, C'.W a = i (C.W (Fin.cast hd a))

def BallIsProductOfAxes : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] [DecidableEq σ] (q : PowerSeriesHom k K σ) (x : σ → K) (ε : σ → Bool) (α : σ → PowerSeriesHom k K Unit),
  IsTranslationBall k q x ε → (∀ l, IsConstantCoeffSection (α l) ∧ ∀ i, α l (x i) = if i = l then
    (if ε i then C (x i) * (1 + X ()) else C (x i) + X ()) else C (x i)) →
  (∀ l f (a : ℕ), coeff (Finsupp.single l a) (q f) = coeff (Finsupp.single () a) (α l f)) ∧
  (∀ (w : SeminormPoint k K) (ρ : σ → ℝ), (∀ l, 0 ≤ ρ l) → (∀ l, IsInvariantUnderPolydisc w (fun _ => ρ l) (α l)) → IsInvariantUnderPolydisc w ρ q) ∧
  ∀ (y : Subalgebra k K) (M : Set K) (v : K) (vl : σ → K), v ∈ M → v ≠ 0 → (∀ l, vl l ≠ 0 ∧ v / vl l ∈ y) →
    (∀ l, Preserves (rescaleFamily (fun _ => vl l) (α l)) y ∧ ∀ m ∈ M, IsUnitMultiple y (rescaleFamily (fun _ => vl l) (α l)) m) →
    Preserves (rescaleFamily (fun _ => v) q) y ∧ ∀ m ∈ M, IsUnitMultiple y (rescaleFamily (fun _ => v) q) m

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
