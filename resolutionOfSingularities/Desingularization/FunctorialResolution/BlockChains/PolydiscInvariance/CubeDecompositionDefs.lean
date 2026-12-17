import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FamilyResults
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (η : A.Point) : Prop := η ∈ A.F.tube A.space ∧ A.c.IsGaussPoint η η
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (η : A.Point) : Prop := IsLogRegularAtCenterOnBlowup A.F s η ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J → A.ModelBoundsTaylorNorm s J η
structure _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeSquare (A₀ Ac AU B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ι υ : Type} [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
    (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K) : Prop where
  cU : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ AU iU u N
  Bc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube Ac B jc (fun a => jU (u a)) N
  BU : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube AU B jU (fun b => jc (μ b)) (fun _ => 1)
  B0 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ B (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim (fun _ => 1) N)
  comm : ∀ f, jU (iU f) = jc (ic f)
structure _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses (A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ι : Type} [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) (η : A₀.Point) (Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K)
    (J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K) (Q : Set (ι → ℝ)) : Prop where
  cube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ fun _ => 1
  mem : η ∈ A₀.F.link
  isG : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint A₀ η
  stΞ : Ac.IsStable Ξ
  stJ : A₀.IsStable J₀
  cpt : IsCompact Q
  ne : Q.Nonempty
  rng : ∀ r ∈ Q, ∀ b, Real.exp (-1) < r b ∧ r b < 1
  good : ∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → IsLogRegularAtCenterOnBlowup Ac.F Ξ ζ
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusion (A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ι : Type} [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) (η : A₀.Point) (Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K)
    (J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K) (Q : Set (ι → ℝ)) : Prop :=
  ∃ (υ : Type) (_ : Fintype υ) (N : υ → ℕ) (c : υ → ℝ), (∀ a, 0 < N a ∧ Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (AU B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K),
      _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeSquare A₀ Ac AU B ic μ iU u N jc jU → ∃ W, B.IsStable W ∧ ∀ r : ι → ℝ, (∀ b, Real.exp (-1) < r b ∧ r b < 1) → ∀ ζ,
        IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r c) η ζ →
        IsLogRegularAtCenterOnBlowup B.F W ζ ∧ IsPrincipalAtCenterOnBlowup B.F W (pullAlong (jc.comp ic) A₀.space J₀) ζ ∧ (r ∈ Q → B.HasTaylorRadiusFormula (pullAlong jc Ac.space Ξ) W ζ)
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (D : Finset (ι → ℕ))
    (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.IdealSheaf k B.K :=
  fun R => Desingularization.LogRegularModels.spanIn R (⋃ d ∈ D, (fun g => g * ∏ b, v b ^ d b) '' pullAlong i A.space (J d) R)
variable (k)

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealOfPreservedIdeal : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (R₀ z : Subalgebra k A.K) (l : List (LocalPresentation k A.K)) (T : Set A.K) (j p : A.K),
  A.IsStable s → R₀ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s → A.c.IsPresentationWordAt R₀ l → T.Finite → T ⊆ R₀ → A.uniformizerIdeal R₀ = Desingularization.LogRegularModels.spanIn R₀ {p} →
  (∃ n : ℕ, p ^ n ∈ Desingularization.LogRegularModels.spanIn R₀ T) → (∀ q ∈ l, PreservesCoeffs q.τ (Desingularization.LogRegularModels.spanIn R₀ T)) → j ∈ T → j ≠ 0 → z ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R₀ T j) →
  Desingularization.LogRegularModels.Dominates z R₀ → ∃ I, A.IsStable I ∧ z ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentredPointDataAtGaussPoint : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (η : A.Point) (R : Subalgebra k A.K) (l : List (LocalPresentation k A.K)) (p : A.K),
  A.IsStable s → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint A η → A.idealNorm A.F.π η < 1 → IsCenterOnNormalizedBlowup A.F s η R → A.c.IsPresentationWordAt R (A.c.tor :: l) → A.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R {p} →
  (∀ q ∈ l, ¬ Desingularization.LogRegularModels.IsUnitIn R q.T) → IsPoint R ∧ IsLocalizationOf R η.R ∧ p ∈ Desingularization.LogRegularModels.nonUnits R ∧ Desingularization.LogRegularModels.IsUnitIn η.R p ∧
    (IsInvariantUnderUnitPolydisc η A.c.tor.τ ∧ PreservesCoeffs A.c.tor.τ R ∧ ∃ S ≤ R, A.F.G.IsInvariant S ∧ SpansFractionField S) ∧
    ∀ q ∈ l, (∃ S, IsFamilyAt η R S q) ∧ PreservesCoeffs q.τ R ∧ ∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, MapsToUnitMultiple R q.τ m
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBallOfUnitRadius : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (η : A.Point) (R : Subalgebra k A.K), A.IsStable s → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint A η → IsCenterOnNormalizedBlowup A.F s η R →
  (∃ m ∈ A.c.M, ∃ q ∈ m.presentationsAt R, Desingularization.LogRegularModels.IsUnitIn R q.T) → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall A s η
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N →
  (∀ z ∈ B.F.tube B.space, ∀ w η ζ, IsRestriction i z w → A.c.IsGaussPoint w η → B.c.IsGaussPoint z ζ → IsGaussExtension i v (fun a => z.v (v a)) η ζ) ∧
  (∀ η ζ (c : ι → ℝ), η ∈ A.F.tube A.space → (∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1) → IsGaussExtension i v c η ζ →
    ζ ∈ B.F.tube B.space ∧ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint A η → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint B ζ) ∧ ∀ s, A.F.IsAdmissibleIdeal A.space s → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall A s η → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall B (pullAlong i A.space s) ζ)
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentersOnCubesAndBlowups : Prop := (∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ z ∈ B.F.tube B.space, ∀ w y y' p, IsRestriction i z w → IsCenterOnNormalizedBlowup A.F s w y →
    IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s) z y' → A.uniformizerIdeal y = Desingularization.LogRegularModels.spanIn y {p} → B.uniformizerIdeal y' = Desingularization.LogRegularModels.spanIn y' {i p} ∧
    y' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (y : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a))))) ∧
  ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) (y y' : Subalgebra k A.K) (f g : A.K), A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space a →
    A.F.IsAdmissibleIdeal A.space b → w ∈ A.F.tube A.space → IsCenterOnNormalizedBlowup A.F s w y → IsCenterOnNormalizedBlowup A.F (mulIdeal s (addIdeal a b)) w y' → Desingularization.LogRegularModels.pullback A.space a y = Desingularization.LogRegularModels.spanIn y {f} →
    Desingularization.LogRegularModels.pullback A.space b y = Desingularization.LogRegularModels.spanIn y {g} → w.v f ≤ w.v g → y' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((y : Set A.K) ∪ {f / g})))
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ Ξ, B.IsStable Ξ → ∃ (D : Finset (ι → ℕ)) (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A.K) (n : ℕ), D.Nonempty ∧
    (∀ d, A.IsStable (J d)) ∧ ∀ R ∈ B.space, Desingularization.LogRegularModels.integralClosureIdeal R (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v D J R) = Desingularization.LogRegularModels.integralClosureIdeal R (mulIdeal Ξ (principalIdeal ((∏ b, v b) ^ n)) R)
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeRelabelling : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ (B' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i' : A.K →ₐ[k] B'.K) (ι' : Type) [Fintype ι'] (v' : ι' → B'.K) (e : ι ≃ ι'),
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B' i' v' (fun a => N (e.symm a)) → ∃ κ : B.K ≃ₐ[k] B'.K, (∀ f, κ (i f) = i' f) ∧ (∀ a, κ (v a) = v' (e a)) ∧
    ∀ s, B.IsStable s → ∃ s', B'.IsStable s' ∧ ∀ (ζ : B.Point) (ζ' : B'.Point), IsRestriction (κ : B.K →ₐ[k] B'.K) ζ' ζ →
      _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall B s ζ → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall B' s' ζ'
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ η ∈ A.F.tube A.space, ∀ ζ : (ι → ℝ) → B.Point,
    let S := {c : ι → ℝ | ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1};
    (∀ c ∈ S, IsGaussExtension i v c η (ζ c)) → (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal B.space J → ContinuousOn (fun c => B.idealNorm J (ζ c)) S) ∧
    ∀ s, B.F.IsAdmissibleIdeal B.space s → {R | ∃ c ∈ S, IsCenterOnNormalizedBlowup B.F s (ζ c) R}.Finite
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists : Prop := ∀ (A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall Ac Ξ ζ) →
  ∃ (Ξ₁ : Desingularization.LogRegularModels.IdealSheaf k Ac.K) (Γ : Type) (_ : Fintype Γ) (r : Γ → ι → ℝ) (ζ : Γ → Ac.Point) (C : ∀ γ, LogCoordinateSystem (ζ γ))
    (e : ∀ γ, (C γ).CoordinateIndex → ι → ℤ) (D m : ℝ), Ac.IsStable Ξ₁ ∧ IsLogRefinement Ac.F Ξ Ξ₁ ∧ 1 ≤ D ∧ 0 < m ∧ m * D ^ 3 < 1 ∧
    (∀ γ, r γ ∈ Q ∧ IsGaussExtension ic μ (r γ) η (ζ γ) ∧ IsCenterOnNormalizedBlowup Ac.F Ξ₁ (ζ γ) (C γ).R ∧
      Desingularization.LogRegularModels.radical (C γ).R (Ac.uniformizerIdeal (C γ).R) = Desingularization.LogRegularModels.radical (C γ).R {∏ i, (C γ).x i} ∧
      (∀ a, ∃ g, ∃ n : ι → ℤ, (C γ).coord a = ic g * ∏ b, μ b ^ n b) ∧
      (∀ l, if (C γ).isMonomialIndex l then e γ l = 0 else ∃ g, (C γ).coord l = ic g * ∏ b, μ b ^ e γ l b) ∧
      ∃ l, ∀ α : SeriesAlgHom k Ac.K Unit, (C γ).IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc (ζ γ) (fun _ => m) α) ∧
    ∀ r' ∈ Q, ∀ ζ', IsGaussExtension ic μ r' η ζ' → ∃ γ, ζ'.HasCenter (C γ).R ∧
      ∀ l, D⁻¹ ≤ ∏ b, (r' b / r γ b) ^ e γ l b ∧ ∏ b, (r' b / r γ b) ^ e γ l b ≤ D
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) (x y : Subalgebra k A.K) (c : Desingularization.LogRegularModels.LogCoordinates y (A.uniformizerIdeal y))
  (τ : SeriesAlgHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → w ∈ A.F.tube A.space →
  IsCenterOnNormalizedBlowup A.F W w x → IsCenterOnNormalizedBlowup A.F t w y → Desingularization.LogRegularModels.Dominates x y → IsDeformation τ → IsLogTranslation c 1 τ → 0 ≤ r → r ≤ 1 →
  (ballSup A.F t W r w ≤ A.idealNorm W w ↔ BallInUnitBall A.uniformizerIdeal τ x w r) ∧
  ∀ W' x', A.F.IsAdmissibleIdeal A.space W' → IsCenterOnNormalizedBlowup A.F W' w x' → IsLogBlowupPoint A.uniformizerIdeal x x' → (BallInUnitBall A.uniformizerIdeal τ x' w r ↔ BallInUnitBall A.uniformizerIdeal τ x w r)
structure _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria : Prop where
  iff : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    (A.HasTaylorRadiusFormula t W z ↔ ∃ x y, IsCenterOnNormalizedBlowup A.F W z x ∧ IsCenterOnNormalizedBlowup A.F t z y ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal x ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates x y ∧
      ∃ m₁ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (ballSup A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁))
  ref : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t t' W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z : A.Point) y y', A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space t' → A.F.IsAdmissibleIdeal A.space W →
    z ∈ A.F.tube A.space → IsCenterOnNormalizedBlowup A.F t z y → IsCenterOnNormalizedBlowup A.F t' z y' → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y → IsLogBlowupPoint A.uniformizerIdeal y y' → A.HasTaylorRadiusFormula t' W z → A.HasTaylorRadiusFormula t W z
  ring : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z : A.Point) (x y : Subalgebra k A.K) (c : Desingularization.LogRegularModels.LogCoordinates y (A.uniformizerIdeal y))
    (τ : SeriesAlgHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    IsCenterOnNormalizedBlowup A.F W z x → IsCenterOnNormalizedBlowup A.F t z y → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal x → Desingularization.LogRegularModels.Dominates x y → IsDeformation τ → IsLogTranslation c 1 τ → m₁ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x →
    m₂ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x → m₁ / m₂ ∈ x → PreservesCoeffs (rescaleSeries (fun _ => m₁ / m₂) τ) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ b ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleSeries (fun _ => m₁ / m₂) τ)) →
    A.HasTaylorRadiusFormula t W z
  trans : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W J : Desingularization.LogRegularModels.IdealSheaf k A.K) (z ζ : A.Point), A.IsStable t → A.IsStable W → A.IsStable J → z ∈ A.F.tube A.space → A.c.IsGaussPoint z ζ →
    (IsLogRegularAtCenterOnBlowup A.F W ζ → IsPrincipalAtCenterOnBlowup A.F W J ζ → A.ModelBoundsTaylorNorm W J z) ∧ (A.HasTaylorRadiusFormula t W ζ → A.HasTaylorRadiusFormula t W z)
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.MonomialsOrderedByStableBlowup : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (y : Subalgebra k A.K) (S : Finset B.K), A.IsStable s → y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s →
    (∀ f ∈ S, ∃ a ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, ∃ b ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, ∃ n : ι → ℤ, f = i a / i b * ∏ t, v t ^ n t) →
    ∃ I, B.IsStable I ∧ ∀ y' : Subalgebra k B.K, IsLocalSubalgebra y' → (∃ R ∈ B.space, Desingularization.LogRegularModels.Dominates y' R) → Desingularization.LogRegularModels.Dominates y' (y.map i) →
      (∃ T ⊆ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y', T.Finite ∧ Desingularization.LogRegularModels.pullback B.space I y' = Desingularization.LogRegularModels.spanIn y' T) ∧
      (IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space I) y' → ∀ f ∈ S, ∀ g ∈ S, f / g ∈ y' ∨ g / f ∈ y')
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall : Prop := ∀ (A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∃ r ∈ Q, ∃ ζ, IsGaussExtension ic μ r η ζ ∧ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall Ac Ξ ζ) → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusion A₀ Ac ic μ η Ξ J₀ Q
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfNotInvariantUnderUnitBall (n : ℕ) : Prop := ∀ (A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q, A₀.effectiveDim ≤ n →
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall Ac Ξ ζ) → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusion A₀ Ac ic μ η Ξ J₀ Q
end Desingularization.SemistableReduction.CubeTranslations
