import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure WeightedBoundProperties : Prop where
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {ρ ρ' : σ → ℝ} {F : MvPowerSeries σ K} {t t' : ℝ},
    IsBoundedOnPolydisc w ρ F t → (∀ i, 0 ≤ ρ' i ∧ ρ' i ≤ ρ i) → t ≤ t' → IsBoundedOnPolydisc w ρ' F t'
  nonneg : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ},
    IsBoundedOnPolydisc w ρ F t → w.v (constantCoeff F) ≤ t ∧ 0 ≤ t
  const : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ}, (∀ i, 0 ≤ ρ i) →
    (∀ f ∈ w.R, IsBoundedOnPolydisc w ρ (C f) (w.v f)) ∧ ∀ i, IsBoundedOnPolydisc w ρ (X i) (ρ i)
  add : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F t → IsBoundedOnPolydisc w ρ G t → IsBoundedOnPolydisc w ρ (F + G) t ∧ IsBoundedOnPolydisc w ρ (F - G) t
  mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {s t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F s → IsBoundedOnPolydisc w ρ G t → IsBoundedOnPolydisc w ρ (F * G) (s * t)
  cancel : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint vk K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {s s' t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F s → IsBoundedOnPolydisc w ρ G s' → IsBoundedOnPolydisc w ρ (F * G) t → ∀ d e,
    w.v (coeff d F) * radiusPow ρ d * (w.v (coeff e G) * radiusPow ρ e) ≤ t
  inv : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} {F : MvPowerSeries σ K}, (∀ i, 0 ≤ ρ i) →
    IsUnitIn w.R (constantCoeff F) → IsBoundedOnPolydisc w ρ F (w.v (constantCoeff F)) → IsBoundedOnPolydisc w ρ F⁻¹ (w.v (constantCoeff F))⁻¹
  subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {w : SeminormPoint vk K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {F : MvPowerSeries σ K}
    {c : σ → MvPowerSeries σ' K} {t : ℝ}, (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ ρ' i) → IsBoundedOnPolydisc w ρ F t →
    (∀ i, constantCoeff (c i) = 0 ∧ IsBoundedOnPolydisc w ρ' (c i) (ρ i)) → IsBoundedOnPolydisc w ρ' (subst c F) t
  dbl_iff : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K) {f : K} {t : ℝ}, IsBoundedOnPolydisc w (Sum.elim ρ ρ') (composeExpansions τ₁ τ₂ f) t ↔
    ∀ d e, coeff d (τ₁ (coeff e (τ₂ f))) ∈ w.R ∧ w.v (coeff d (τ₁ (coeff e (τ₂ f)))) * radiusPow ρ d * radiusPow ρ' e ≤ t
  double_of_fixes : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {τ₁ : K → MvPowerSeries σ K}
    {τ₂ : K → MvPowerSeries σ' K} {f : K} {t : ℝ}, (∀ i, 0 ≤ ρ' i) → IsInvariantUnderPolydisc w ρ τ₁ → IsBoundedOnPolydisc w ρ' (τ₂ f) t →
    IsBoundedOnPolydisc w (Sum.elim ρ ρ') (composeExpansions τ₁ τ₂ f) t
  fixes_word : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} (l : List (LocalPresentation vk K)), (∀ p ∈ l, IsInvariantUnderUnitPolydisc w p.τ) → IsInvariantUnderUnitPolydisc w (expansionOfList l).τ
  schwarz : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} {F : MvPowerSeries (σ ⊕ σ') K} {t c : ℝ},
    (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ ρ' i) → 0 ≤ c → c ≤ 1 → IsBoundedOnPolydisc w (Sum.elim ρ ρ') F t →
    (∀ d, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d F = 0) →
    IsBoundedOnPolydisc w (Sum.elim ρ fun i => c * ρ' i) F (c * t)
  integral : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint vk K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {s : ℝ}
    (P : Polynomial (MvPowerSeries σ K)), (∀ i, 0 ≤ ρ i) → IsBoundedOnPolydisc w ρ F s → P.Monic → (∀ i, IsBoundedOnPolydisc w ρ (P.coeff i) 1) →
    P.eval F = 0 → IsBoundedOnPolydisc w ρ F 1
  frac : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K}, (∀ i, 0 ≤ ρ i) → IsDeformationMap τ →
    IsLocalizationOf A w.R → (∀ f ∈ A, IsBoundedOnPolydisc w ρ (τ f) (w.v f)) → IsInvariantUnderPolydisc w ρ τ
  scl_iff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {v : σ → K} {t : ℝ},
    (∀ i, IsUnitIn w.R (v i)) → (IsBoundedOnPolydisc w ρ (rescale v F) t ↔ IsBoundedOnPolydisc w (fun i => w.v (v i) * ρ i) F t)
  exists_deformation_eq_rescale : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) (v : σ → K), IsDeformationMap τ → ∃ τ' : PowerSeriesHom vk K σ, IsDeformationMap τ' ∧ ∀ f, τ' f = rescaleBy v τ f
  rp_const : ∀ {σ : Type} (r : ℝ) (d : σ →₀ ℕ), radiusPow (fun _ => r) d = r ^ Finsupp.degree d
  gauss_iff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {F : MvPowerSeries σ K} {s t : ℝ}, IsBoundedOnPolydisc w (fun _ => 1) F s →
    (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F ≤ t ↔ IsBoundedOnPolydisc w (fun _ => 1) F t)
  keeps : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} {ρ : σ → ℝ} {F : MvPowerSeries σ K}, w.HasCenter R →
    (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) → HasCoeffsIn R F → IsBoundedOnPolydisc w ρ F 1

structure BoundedOnBlowupAndDivisors : Prop where
  up : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint vk K} {ρ : σ → ℝ} (τ : PowerSeriesHom vk K σ) {S y : Subalgebra vk.integer K} {T : Set K} {j : K},
    (∀ i, 0 ≤ ρ i) → IsDeformationMap τ → IsNormal S → S ≤ w.R → T ⊆ S → j ∈ T → IsUnitIn w.R j → (∀ f ∈ S, IsBoundedOnPolydisc w ρ (τ f) 1) →
    (∀ f ∈ T, IsBoundedOnPolydisc w ρ (τ f) (w.v j)) → y ∈ spec (normalizedBlowupChart S T j) → w.HasCenter y → ∀ f ∈ y, IsBoundedOnPolydisc w ρ (τ f) 1
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint vk K} {ρ : σ → ℝ} (τ : PowerSeriesHom vk K σ) {y : Subalgebra vk.integer K} {p m : K},
    (∀ i, 0 ≤ ρ i) → IsDeformationMap τ → y ≤ w.R → (∀ f ∈ y, IsBoundedOnPolydisc w ρ (τ f) 1) → p ∈ y → IsUnitIn w.R p → IsBoundedOnPolydisc w ρ (τ p) (w.v p) →
    m ∈ y → p ∈ radical y {m} → IsBoundedOnPolydisc w ρ (τ m) (w.v m)

def UniformDenominators : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) (R B R₁ : Subalgebra vk.integer K) (p : K) (T : Set K), IsDeformationMap τ → MapsCoeffsInto τ R →
  p ∈ R → p ≠ 0 → ScalesByUnit R τ p → T.Finite → (∀ g ∈ T, ∃ n : ℕ, p ^ n * g ∈ R) →
  B = Algebra.adjoin vk.integer ((R : Set K) ∪ T) → IsLocalizationOf B R₁ → ∃ M₀ : ℕ, ∀ M ≥ M₀, MapsCoeffsInto (rescaleBy (fun _ => p ^ M) τ) R₁

def MapsCoeffsIntoDescends : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) (S z ξ : Subalgebra vk.integer K) (p : K), IsDeformationMap τ → IsLocalSubalgebra z → S ≤ z → z ≤ ξ →
  p ∈ z → p ≠ 0 → (∀ f ∈ ξ, ∀ n : ℕ, p ^ n * f ∈ z → f ∈ z) → (∀ f ∈ S, ∀ d, ∃ n : ℕ, p ^ n * coeff d (τ f) ∈ z) →
  (∀ f ∈ z, ∃ b ∈ S, b ∈ monomials (principalIdeal p) z ∧ f * b ∈ S) → MapsCoeffsInto τ ξ → (∀ b ∈ monomials (principalIdeal p) z, ScalesByUnit ξ τ b) →
  MapsCoeffsInto τ z ∧ ∀ b ∈ monomials (principalIdeal p) z, ScalesByUnit z τ b

def ChartFromBlowup : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η η₁ : SeminormPoint vk K) (R₀ : Subalgebra vk.integer K) (P : List (LocalPresentation vk K)) (φ : LocalPresentation vk K) (C : FramedSemistableRing η₁) (p : K),
  IsPoint R₀ → η.HasCenter R₀ → IsUnitIn η.R p → (∀ f ∈ η.R, ∃ b ∈ R₀, IsUnitIn η.R b ∧ f * b ∈ R₀) → φ ∈ P →
  (∀ q ∈ P, MapsCoeffsInto q.τ R₀ ∧ ScalesByUnit R₀ q.τ p ∧ C.PreservesCoordinates q.τ) →
  η₁.R = ⊤ → (∀ f ∈ R₀, η₁.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (φ.τ f)) → C.HasMonomialDenominators R₀ → p ∈ R₀ → C.IsMonomial p →
  p ∈ span C.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c} → C.s = 0 →
  ∃ (T : Set K) (s z : Subalgebra vk.integer K) (j : K) (C' : FramedSemistableRing η), T.Finite ∧ T ⊆ R₀ ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, p ^ n ∈ T) ∧
    (∀ q ∈ P, MapsCoeffsInto q.τ (span R₀ T)) ∧ s = normalizedBlowupChart R₀ T j ∧ z ∈ spec s ∧ C'.R = z ∧ C.R ∈ spec z ∧ IsGenericTranslate φ.τ z C.R ∧
    (∀ q ∈ P, C'.PreservesCoordinates q.τ) ∧ C'.HasMonomialDenominators R₀ ∧ (∃ h : C'.r = C.r, ∀ i, IsUnitIn C.R (C'.x i / C.x (Fin.cast h i))) ∧
    (∀ f ∈ C.R, ∀ n : ℕ, p ^ n * f ∈ z → f ∈ z) ∧ (∀ m ∈ z, m ∈ monomials (principalIdeal p) z ↔ C'.IsMonomial m) ∧ C'.s = 0

structure SemistableChartLogCoordinates : Prop where
  toLog : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (πR : Set K), C.s = 0 →
    radical C.R πR = radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j} →
    ∃ (L : LogCoordinates C.R πR) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d),
      (∀ q, q ∈ L.monoid ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * C.ϖ ^ q.2 i) ≤ 1) ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧ ∀ i, L.W i = C.W (Fin.cast hd i)
  ofLog : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} {R : Subalgebra vk.integer K} {πR : Set K} (L : LogCoordinates R πR), IsPoint R → η.HasCenter R →
    L.IsSemistable → L.m ≠ 0 → ∃ (C : FramedSemistableRing η) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d), C.R = R ∧
      radical R πR = radical R {algebraMap k K C.ϖ * ∏ j, C.x' j} ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧ (∀ i, L.W i = C.W (Fin.cast hd i)) ∧
      C.s = 0
  mon : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η), (∀ i, C.x i ∈ nonunitsIn C.R) ∧
    (∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ monomials (principalIdeal (algebraMap k K C.ϖ * ∏ j, C.x' j)) C.R) ∧
    ((∀ f ∈ C.R, ∀ g ∈ C.R, C.IsMonomial (f * g) → C.IsMonomial f) ∧
      ∀ a, ∀ f ∈ C.R, ∀ g ∈ C.R, f * g / C.x' a ∈ C.R → f / C.x' a ∈ C.R ∨ g / C.x' a ∈ C.R) ∧
    (∀ f g, C.IsMonomial f → C.IsMonomial g → C.IsMonomial (f * g) ∧ C.IsMonomial f⁻¹ ∧ f ≠ 0) ∧
    ∀ {σ : Type} (τ : PowerSeriesHom vk K σ), IsDeformationMap τ → C.PreservesCoordinates τ → ∀ f, C.IsMonomial f → ScalesByUnit C.R τ f
  ball : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η), (∃ q : PowerSeriesHom vk K C.CoordIndex, IsTranslationBall vk q C.coord C.isMultiplicative ∧ C.PreservesCoordinates q) ∧
    (∀ l, ∃ α : PowerSeriesHom vk K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesCoordinates α) ∧
    ∃ A h, A.FG ∧ C.R ∈ spec A ∧ IsStandardEtale (insert C.complementaryCoord (Set.range C.coord)) C.coord A h ∧ IsUnitIn C.R h ∧ C.complementaryCoord ∈ A
  adj : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K'] {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} (C : FramedSemistableRing η) (i : K →ₐ[k] K') {s : ℕ}
    (v : Fin s → K'), IsPurelyTranscendentalBy i v → IsRestriction i η' η → (∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) →
    ∃ (C' : FramedSemistableRing η') (hr : C'.r = C.r) (hs : C'.s = C.s + s) (hc : C'.c = C.c) (hd : C'.d = C.d),
      IsLocalizationOf (Algebra.adjoin vk.integer (i '' (C.R : Set K) ∪ Set.range v)) C'.R ∧
      (∀ a, C'.x a = i (C.x (Fin.cast hr a))) ∧ (∀ a, C'.x' a = Fin.append (fun b => i (C.x' b)) v (Fin.cast hs a)) ∧
      (∀ a, C'.y a = i (C.y (Fin.cast hc a))) ∧ ∀ a, C'.W a = i (C.W (Fin.cast hd a))

def BallIsProductOfAxes : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] [DecidableEq σ] (q : PowerSeriesHom vk K σ) (x : σ → K) (ε : σ → Bool) (α : σ → PowerSeriesHom vk K Unit),
  IsTranslationBall vk q x ε → (∀ l, IsDeformationMap (α l) ∧ ∀ i, α l (x i) = if i = l then
    (if ε i then C (x i) * (1 + X ()) else C (x i) + X ()) else C (x i)) →
  (∀ l f (a : ℕ), coeff (Finsupp.single l a) (q f) = coeff (Finsupp.single () a) (α l f)) ∧
  (∀ (w : SeminormPoint vk K) (ρ : σ → ℝ), (∀ l, 0 ≤ ρ l) → (∀ l, IsInvariantUnderPolydisc w (fun _ => ρ l) (α l)) → IsInvariantUnderPolydisc w ρ q) ∧
  ∀ (y : Subalgebra vk.integer K) (M : Set K) (v : K) (vl : σ → K), v ∈ M → v ≠ 0 → (∀ l, vl l ≠ 0 ∧ v / vl l ∈ y) →
    (∀ l, MapsCoeffsInto (rescaleBy (fun _ => vl l) (α l)) y ∧ ∀ m ∈ M, ScalesByUnit y (rescaleBy (fun _ => vl l) (α l)) m) →
    MapsCoeffsInto (rescaleBy (fun _ => v) q) y ∧ ∀ m ∈ M, ScalesByUnit y (rescaleBy (fun _ => v) q) m

def VisibleDescends : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [Finite σ'] (q φ : PowerSeriesHom vk K σ) (α₀ α : PowerSeriesHom vk K σ') (x : σ → K) (ε : σ → Bool)
    {ι : Type} (v : ι → K) (Rs z ξ : Subalgebra vk.integer K) (M : Set K) (h u u' : K),
  IsDeformationMap q → IsDeformationMap α₀ → IsSeparablyGenerated vk (Sum.elim x v) → IsTranslationBy q x ε X 1 → (∀ a, q (v a) = C (v a) ∧ α₀ (v a) = C (v a)) →
  (∀ i, x i ∈ Rs ∧ (ε i = true → x i ≠ 0 ∧ h / x i ∈ Rs)) → h ∈ Rs → h ≠ 0 →
  MapsCoeffsInto (rescaleBy (fun _ => h) q) Rs → MapsCoeffsInto (rescaleBy (fun _ => h) α₀) Rs → ScalesByUnit Rs (rescaleBy (fun _ => h) q) h →
  q u = C u → q u' = C u' → α₀ u = C u → α₀ u' = C u' → u ≠ 0 →
  (∀ f, φ f = rescaleBy (fun _ => u) q f) → (∀ f, α f = rescaleBy (fun _ => u') α₀ f) →
  IsPoint z → Rs ≤ z → u / h ∈ nonunitsIn z → u' / h ^ 4 ∈ nonunitsIn z → MapsCoeffsInto φ z → MapsCoeffsInto α z → IsGenericTranslate φ z ξ →
  (∀ m ∈ M, m ≠ 0 ∧ ScalesByUnit z φ m ∧ ScalesByUnit z α m) → ∀ M' : Set K, (∀ m' ∈ M', ∃ m ∈ M, IsUnitIn ξ (m' / m)) →
  MovesVisibly ξ M' α → MovesVisibly z M α
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
