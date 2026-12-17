import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
structure CellDecomposition (A₀ Ac : LocalizedFrame k) {ι : Type} [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) (η : A₀.Point) (Ξ : IdealSheaf k Ac.K)
    (Q : Set (ι → ℝ)) where
  Ξ₁ : IdealSheaf k Ac.K
  Γ : Type
  [instFintypeCells : Fintype Γ]
  r : Γ → ι → ℝ
  ζ : Γ → Ac.Point
  C : ∀ γ, LogRegularLocalRing (ζ γ)
  e : ∀ γ, (C γ).CoordinateIndex → ι → ℤ
  D : ℝ
  m : ℝ
  st : Ac.IsStable Ξ₁
  ref : IsLogRefinement Ac.F Ξ Ξ₁
  D_ge : 1 ≤ D
  m_pos : 0 < m
  m_lt : m * D ^ 3 < 1
  cell : ∀ γ, r γ ∈ Q ∧ IsGaussExtension ic μ (r γ) η (ζ γ) ∧ IsCenterOnBlowup Ac.F Ξ₁ (ζ γ) (C γ).R ∧
      radicalIn (C γ).R (Ac.boundaryIdeal (C γ).R) = radicalIn (C γ).R {∏ i, (C γ).x i} ∧
      (∀ a, ∃ g, ∃ n : ι → ℤ, (C γ).coord a = ic g * ∏ b, μ b ^ n b) ∧
      (∀ l, if (C γ).isLogCoord l then e γ l = 0 else ∃ g, (C γ).coord l = ic g * ∏ b, μ b ^ e γ l b) ∧
      ∃ l, ∀ α : PowerSeriesHom k Ac.K Unit, (C γ).IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc (ζ γ) (fun _ => m) α
  cover : ∀ r' ∈ Q, ∀ ζ', IsGaussExtension ic μ r' η ζ' → ∃ γ, ζ'.HasCenterOn (C γ).R ∧
      ∀ l, D⁻¹ ≤ ∏ b, (r' b / r γ b) ^ e γ l b ∧ ∏ b, (r' b / r γ b) ^ e γ l b ≤ D
  S : Finset (ι → ℕ)
  J : (ι → ℕ) → IdealSheaf k A₀.K
  n : ℕ
  S_ne : S.Nonempty
  J_st : ∀ d, A₀.IsStable (J d)
  hom : ∀ R ∈ Ac.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (monomialIdealSum A₀ Ac ic μ S J R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R)
attribute [instance] CellDecomposition.instFintypeCells
section
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf k Ac.K}
  {Q : Set (ι → ℝ)} (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (J₀ : IdealSheaf k A₀.K)
def GaussPointModel (AU : LocalizedFrame k) {υ : Type} (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (c : υ → ℝ) (η' : AU.Point) : Prop :=
  ∃ (I : IdealSheaf k AU.K) (z : Subalgebra k AU.K), AU.IsStable I ∧ IsCenterOnBlowup AU.F I η' z ∧ IsLogRegular AU.boundaryIdeal z ∧
    IsPrincipalAt (pullback AU.space (pullbackIdeal iU A₀.space J₀)) z ∧ (∀ d ∈ X.S, IsPrincipalAt (pullback AU.space (pullbackIdeal iU A₀.space (X.J d))) z) ∧
    ∀ γ, ∃ (cp : ι ↪ υ) (κ : Ac.K →ₐ[k] AU.K) (ℓ : (X.C γ).CoordinateIndex → υ) (Fz : (X.C γ).CoordinateIndex → Prop),
      (∀ f, κ (ic f) = iU f) ∧ (∀ b, κ (μ b) = u (cp b) ∧ c (cp b) = X.r γ b) ∧ (∀ l, ℓ l ∉ Set.range cp) ∧
      (∃ l, Fz l ∧ X.D * c (ℓ l) ≤ 1 ∧ ∀ l', ¬ Fz l' → X.D ^ 2 * c (ℓ l) ≤ c (ℓ l')) ∧
      ∀ l (αc : PowerSeriesHom k Ac.K Unit) (αU : PowerSeriesHom k AU.K Unit), (X.C γ).IsCoordinateTranslation l αc →
        IsExtensionFixing κ (fun a : {a // a ∉ Set.range cp} => u a) αc αU →
        Preserves (rescaleFamily (fun _ => u (ℓ l)) αU) z ∧ (∀ m ∈ monomials AU.boundaryIdeal z, IsUnitMultiple z (rescaleFamily (fun _ => u (ℓ l)) αU) m) ∧
        (Fz l → MovesVisibly z {m | ∃ a ∈ monomials AU.boundaryIdeal z, ∃ b ∈ monomials AU.boundaryIdeal z, m = a / b} (rescaleFamily (fun _ => u (ℓ l)) αU))
def CubeCoordinateData (A₁ : LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) : Prop :=
  ∃ (s : IdealSheaf k A₁.K) (R : Subalgebra k A₁.K) (p₀ : A₁.K) (j : ℕ) (K₀ : IntermediateField k A₁.K) (χ : Fin j → A₁.K)
    (l P : List (LocalPresentation k A₁.K)) (σ : X.Γ → LogRegularLocalRing η₁) (α : ∀ γ, (σ γ).CoordinateIndex → PowerSeriesHom k A₁.K Unit)
    (em : ∀ γ, (X.C γ).CoordinateIndex ↪ (σ γ).CoordinateIndex) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)) (τ : LogRegularLocalRing η₁) (q : PowerSeriesHom k A₁.K τ.CoordinateIndex),
    A₁.IsStable s ∧ IsCenterOnBlowup A₁.F s η₁ R ∧ A₁.boundaryIdeal R = spanIn R {p₀} ∧ A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) ∧ (∀ x ∈ l, x ∈ P) ∧
    IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space (X.J d))) R) ∧
    Algebra.trdeg k K₀ ≤ A₀.effectiveDim ∧
    DirectionHypotheses K₀ χ η₁ R P (p₀ * ∏ a, v a) σ α (fun γ a => a ∈ Set.range (em γ)) X.D X.m τ q ∧
    (∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₁.F.G (χ i)) ∧ (K₀ : Set A₁.K) = A₁.F.G.pc 0 ∧
    ∀ γ, (∀ f, κ γ (ic f) = i₁ f) ∧ (∀ b, κ γ (μ b) = v (γ, b)) ∧
      ∀ a (αc : PowerSeriesHom k Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc →
        IsExtensionFixing (κ γ) (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α γ (em γ a))
end
variable (k)
def CubeCoordinateDataExists : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ) → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point), IsCube A₀ A₁ i₁ v (fun _ => 1) →
  IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ → CubeCoordinateData X J₀ A₁ i₁ v η₁
def ThetaCubeExists (n : ℕ) : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  A₀.effectiveDim ≤ n → LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ) →
  ∀ X : CellDecomposition A₀ Ac ic μ η Ξ Q, ∃ (υ : Type) (_ : Fintype υ) (N : υ → ℕ) (c : υ → ℝ),
    (∀ a, 0 < N a ∧ Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (AU : LocalizedFrame k) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (η' : AU.Point), IsCube A₀ AU iU u N → IsGaussExtension iU u c η η' →
      GaussPointModel X J₀ AU iU u c η'
def GoodIdealOnSquareExists : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (υ : Type) [Fintype υ] (N : υ → ℕ) (c : υ → ℝ)
  (AU B : LocalizedFrame k) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K) (η' : AU.Point),
  (∀ a, Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) → CubeSquare A₀ Ac AU B ic μ iU u N jc jU → IsGaussExtension iU u c η η' →
  GaussPointModel X J₀ AU iU u c η' → ∃ W, B.IsStable W ∧ ∀ r : ι → ℝ, (∀ b, Real.exp (-1) < r b ∧ r b < 1) → ∀ ζ,
    IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r c) η ζ →
    IsLogRegularAtCenter B.F W ζ ∧ IsPrincipalAtCenter B.F W (pullbackIdeal (jc.comp ic) A₀.space J₀) ζ ∧ (r ∈ Q → B.HasBallRadius (pullbackIdeal jc Ac.space Ξ) W ζ)
def TorusPreservesSpanOfWeightBasis : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j r : ℕ} (G : TorusGrading k K j) (tor : LocalPresentation k K) (K₀ : IntermediateField k K) (χ : Fin r → K)
  {σ : Fin r → Type} [∀ a, Finite (σ a)] (t : ∀ a, PowerSeriesHom k K (σ a)) (x : ∀ a, σ a), IsTorusPresentation G tor → IsPureTranscendentalBy K₀.val χ →
  (∀ f ∈ K₀, f ∈ G.pc 0) → (∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (χ a)) →
  (∀ a, (∀ f ∈ K₀, t a f = C f) ∧ ∀ a', t a (χ a') = if a' = a then C (χ a') * (1 + X (x a)) else C (χ a')) →
  ∀ (R : Subalgebra k K) (I : Set K), (∀ a, Preserves (t a) (spanIn R I)) → Preserves tor.τ (spanIn R I)
def TorusSplitsHomogeneousCharacters : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (tor : LocalPresentation k K), IsTorusPresentation G tor →
  ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation k K), IsPureTranscendentalBy (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧ (∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (χ a)) ∧
    (∀ a, IsTorusFamily (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).IsGroupLaw ∧ (t a).T = 1 ∧
      (∀ η : SeminormPoint k K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
      (∀ S R : Subalgebra k K, G.IsGradedSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsCarriedBy R S (t a).τ) ∧
      ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) (t a).τ f) ∧
    ∀ R : Subalgebra k K, (∀ a, Preserves (t a).τ R) → Preserves tor.τ R ∧
      (∀ I : Set K, (∀ a, Preserves (t a).τ (spanIn R I)) → Preserves tor.τ (spanIn R I)) ∧
      ∀ x, (∀ a, IsUnitMultiple R (t a).τ x) → IsUnitMultiple R tor.τ x
def LogBallCriterion : Prop := ∀ (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (z : A.Point) (x y : Subalgebra k A.K) (σ : Type) [Fintype σ]
    (q : PowerSeriesHom k A.K σ) (s : σ → A.K) (ε : σ → Bool) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    IsCenterOnBlowup A.F W z x → IsCenterOnBlowup A.F t z y → IsLogRegular A.boundaryIdeal x → IsLogRegular A.boundaryIdeal y → Dominates x y → IsTranslationBall k q s ε → Preserves q y →
    (∀ i, if ε i then ∃ m ∈ monomials A.boundaryIdeal y, ∃ m' ∈ monomials A.boundaryIdeal y, s i = m / m' else s i ∈ y) →
    (∀ m ∈ monomials A.boundaryIdeal y, IsUnitMultiple y q m) → m₁ ∈ monomials A.boundaryIdeal x →
    m₂ ∈ monomials A.boundaryIdeal x → m₁ / m₂ ∈ x → Preserves (rescaleFamily (fun _ => m₁ / m₂) q) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ monomials A.boundaryIdeal x, ∃ b ∈ monomials A.boundaryIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleFamily (fun _ => m₁ / m₂) q)) →
    A.HasBallRadius t W z
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
