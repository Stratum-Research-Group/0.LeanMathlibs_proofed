import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
structure CellDecomposition (A₀ Ac : LocalizedFrame k) {ι : Type} [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) (η : A₀.Point) (Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K)
    (Q : Set (ι → ℝ)) where
  Ξ₁ : Desingularization.LogRegularModels.IdealSheaf k Ac.K
  Γ : Type
  [instFintypeIndex : Fintype Γ]
  r : Γ → ι → ℝ
  ζ : Γ → Ac.Point
  C : ∀ γ, LogCoordinateSystem (ζ γ)
  e : ∀ γ, (C γ).CoordinateIndex → ι → ℤ
  D : ℝ
  m : ℝ
  st : Ac.IsStable Ξ₁
  ref : IsLogRefinement Ac.F Ξ Ξ₁
  D_ge : 1 ≤ D
  m_pos : 0 < m
  m_lt : m * D ^ 3 < 1
  cell : ∀ γ, r γ ∈ Q ∧ IsGaussExtension ic μ (r γ) η (ζ γ) ∧ IsCenterOnNormalizedBlowup Ac.F Ξ₁ (ζ γ) (C γ).R ∧
      Desingularization.LogRegularModels.radical (C γ).R (Ac.uniformizerIdeal (C γ).R) = Desingularization.LogRegularModels.radical (C γ).R {∏ i, (C γ).x i} ∧
      (∀ a, ∃ g, ∃ n : ι → ℤ, (C γ).coord a = ic g * ∏ b, μ b ^ n b) ∧
      (∀ l, if (C γ).isMonomialIndex l then e γ l = 0 else ∃ g, (C γ).coord l = ic g * ∏ b, μ b ^ e γ l b) ∧
      ∃ l, ∀ α : SeriesAlgHom k Ac.K Unit, (C γ).IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc (ζ γ) (fun _ => m) α
  cover : ∀ r' ∈ Q, ∀ ζ', IsGaussExtension ic μ r' η ζ' → ∃ γ, ζ'.HasCenter (C γ).R ∧
      ∀ l, D⁻¹ ≤ ∏ b, (r' b / r γ b) ^ e γ l b ∧ ∏ b, (r' b / r γ b) ^ e γ l b ≤ D
  S : Finset (ι → ℕ)
  J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A₀.K
  n : ℕ
  S_ne : S.Nonempty
  J_st : ∀ d, A₀.IsStable (J d)
  hom : ∀ R ∈ Ac.space, Desingularization.LogRegularModels.integralClosureIdeal R (homogeneousIdeal A₀ Ac ic μ S J R) = Desingularization.LogRegularModels.integralClosureIdeal R (mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R)
attribute [instance] CellDecomposition.instFintypeIndex
section
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K}
  {Q : Set (ι → ℝ)} (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K)
def IsCubeModel (AU : LocalizedFrame k) {υ : Type} (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (c : υ → ℝ) (η' : AU.Point) : Prop :=
  ∃ (I : Desingularization.LogRegularModels.IdealSheaf k AU.K) (z : Subalgebra k AU.K), AU.IsStable I ∧ IsCenterOnNormalizedBlowup AU.F I η' z ∧ Desingularization.LogRegularModels.IsLogRegular AU.uniformizerIdeal z ∧
    IsPrincipalAt (Desingularization.LogRegularModels.pullback AU.space (pullAlong iU A₀.space J₀)) z ∧ (∀ d ∈ X.S, IsPrincipalAt (Desingularization.LogRegularModels.pullback AU.space (pullAlong iU A₀.space (X.J d))) z) ∧
    ∀ γ, ∃ (cp : ι ↪ υ) (κ : Ac.K →ₐ[k] AU.K) (ℓ : (X.C γ).CoordinateIndex → υ) (Fz : (X.C γ).CoordinateIndex → Prop),
      (∀ f, κ (ic f) = iU f) ∧ (∀ b, κ (μ b) = u (cp b) ∧ c (cp b) = X.r γ b) ∧ (∀ l, ℓ l ∉ Set.range cp) ∧
      (∃ l, Fz l ∧ X.D * c (ℓ l) ≤ 1 ∧ ∀ l', ¬ Fz l' → X.D ^ 2 * c (ℓ l) ≤ c (ℓ l')) ∧
      ∀ l (αc : SeriesAlgHom k Ac.K Unit) (αU : SeriesAlgHom k AU.K Unit), (X.C γ).IsCoordinateTranslation l αc →
        ExtendsFixing κ (fun a : {a // a ∉ Set.range cp} => u a) αc αU →
        PreservesCoeffs (rescaleSeries (fun _ => u (ℓ l)) αU) z ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal z, MapsToUnitMultiple z (rescaleSeries (fun _ => u (ℓ l)) αU) m) ∧
        (Fz l → MovesVisibly z {m | ∃ a ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal z, ∃ b ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal z, m = a / b} (rescaleSeries (fun _ => u (ℓ l)) αU))
def CubeTranslationData (A₁ : LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) : Prop :=
  ∃ (s : Desingularization.LogRegularModels.IdealSheaf k A₁.K) (R : Subalgebra k A₁.K) (p₀ : A₁.K) (j : ℕ) (K₀ : IntermediateField k A₁.K) (χ : Fin j → A₁.K)
    (l P : List (LocalPresentation k A₁.K)) (σ : X.Γ → LogCoordinateSystem η₁) (α : ∀ γ, (σ γ).CoordinateIndex → SeriesAlgHom k A₁.K Unit)
    (em : ∀ γ, (X.C γ).CoordinateIndex ↪ (σ γ).CoordinateIndex) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)) (τ : LogCoordinateSystem η₁) (q : SeriesAlgHom k A₁.K τ.CoordinateIndex),
    A₁.IsStable s ∧ IsCenterOnNormalizedBlowup A₁.F s η₁ R ∧ A₁.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R {p₀} ∧ A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) ∧ (∀ x ∈ l, x ∈ P) ∧
    IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (pullAlong i₁ A₀.space J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (pullAlong i₁ A₀.space (X.J d))) R) ∧
    Algebra.trdeg k K₀ ≤ A₀.effectiveDim ∧
    DirectionHypotheses K₀ χ η₁ R P (p₀ * ∏ a, v a) σ α (fun γ a => a ∈ Set.range (em γ)) X.D X.m τ q ∧
    (∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A₁.F.G (χ i)) ∧ (K₀ : Set A₁.K) = A₁.F.G.pc 0 ∧
    ∀ γ, (∀ f, κ γ (ic f) = i₁ f) ∧ (∀ b, κ γ (μ b) = v (γ, b)) ∧
      ∀ a (αc : SeriesAlgHom k Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc →
        ExtendsFixing (κ γ) (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α γ (em γ a))
end
variable (k)
def ExistsCubeTranslationData : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ) → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point), IsCube A₀ A₁ i₁ v (fun _ => 1) →
  IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ → CubeTranslationData X J₀ A₁ i₁ v η₁
def ExistsCubeModel (n : ℕ) : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  A₀.effectiveDim ≤ n → CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ) →
  ∀ X : CellDecomposition A₀ Ac ic μ η Ξ Q, ∃ (υ : Type) (_ : Fintype υ) (N : υ → ℕ) (c : υ → ℝ),
    (∀ a, 0 < N a ∧ Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (AU : LocalizedFrame k) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (η' : AU.Point), IsCube A₀ AU iU u N → IsGaussExtension iU u c η η' →
      IsCubeModel X J₀ AU iU u c η'
def ExistsGoodModelOnProductCube : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (υ : Type) [Fintype υ] (N : υ → ℕ) (c : υ → ℝ)
  (AU B : LocalizedFrame k) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K) (η' : AU.Point),
  (∀ a, Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) → CubeSquare A₀ Ac AU B ic μ iU u N jc jU → IsGaussExtension iU u c η η' →
  IsCubeModel X J₀ AU iU u c η' → ∃ W, B.IsStable W ∧ ∀ r : ι → ℝ, (∀ b, Real.exp (-1) < r b ∧ r b < 1) → ∀ ζ,
    IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r c) η ζ →
    IsLogRegularAtCenterOnBlowup B.F W ζ ∧ IsPrincipalAtCenterOnBlowup B.F W (pullAlong (jc.comp ic) A₀.space J₀) ζ ∧ (r ∈ Q → B.HasTaylorRadiusFormula (pullAlong jc Ac.space Ξ) W ζ)
def PreservedByTorusOfBasisTori : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j r : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (tor : LocalPresentation k K) (K₀ : IntermediateField k K) (χ : Fin r → K)
  {σ : Fin r → Type} [∀ a, Finite (σ a)] (t : ∀ a, SeriesAlgHom k K (σ a)) (x : ∀ a, σ a), IsTorusPresentation G tor → IsPureTranscendentalExtension K₀.val χ →
  (∀ f ∈ K₀, f ∈ G.pc 0) → (∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (χ a)) →
  (∀ a, (∀ f ∈ K₀, t a f = C f) ∧ ∀ a', t a (χ a') = if a' = a then C (χ a') * (1 + X (x a)) else C (χ a')) →
  ∀ (R : Subalgebra k K) (I : Set K), (∀ a, PreservesCoeffs (t a) (Desingularization.LogRegularModels.spanIn R I)) → PreservesCoeffs tor.τ (Desingularization.LogRegularModels.spanIn R I)
def TorusSplitsIntoCoordinateTori : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (tor : LocalPresentation k K), IsTorusPresentation G tor →
  ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation k K), IsPureTranscendentalExtension (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧ (∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G (χ a)) ∧
    (∀ a, IsCoordinateTorus (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).IsGroupLaw ∧ (t a).T = 1 ∧
      (∀ η : Desingularization.LogRegularModels.SeminormPoint k K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
      (∀ S R : Subalgebra k K, G.IsInvariant S → S ≤ R → IsLocalSubalgebra R → InHenselization R S (t a).τ) ∧
      ∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f → MapsToUnitMultiple (⊥ : Subalgebra k K) (t a).τ f) ∧
    ∀ R : Subalgebra k K, (∀ a, PreservesCoeffs (t a).τ R) → PreservesCoeffs tor.τ R ∧
      (∀ I : Set K, (∀ a, PreservesCoeffs (t a).τ (Desingularization.LogRegularModels.spanIn R I)) → PreservesCoeffs tor.τ (Desingularization.LogRegularModels.spanIn R I)) ∧
      ∀ x, (∀ a, MapsToUnitMultiple R (t a).τ x) → MapsToUnitMultiple R tor.τ x
def ModelCriterionOfLogBall : Prop := ∀ (A : LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z : A.Point) (x y : Subalgebra k A.K) (σ : Type) [Fintype σ]
    (q : SeriesAlgHom k A.K σ) (s : σ → A.K) (ε : σ → Bool) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    IsCenterOnNormalizedBlowup A.F W z x → IsCenterOnNormalizedBlowup A.F t z y → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal x → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y → Desingularization.LogRegularModels.Dominates x y → IsCoordinateBall k q s ε → PreservesCoeffs q y →
    (∀ i, if ε i then ∃ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, ∃ m' ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, s i = m / m' else s i ∈ y) →
    (∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, MapsToUnitMultiple y q m) → m₁ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x →
    m₂ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x → m₁ / m₂ ∈ x → PreservesCoeffs (rescaleSeries (fun _ => m₁ / m₂) q) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ b ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleSeries (fun _ => m₁ / m₂) q)) →
    A.HasTaylorRadiusFormula t W z
end Desingularization.SemistableReduction.CubeTranslations
