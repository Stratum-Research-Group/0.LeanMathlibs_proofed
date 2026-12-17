import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
structure CellDecomposition (A₀ Ac : LocalizedFrame vk) {ι : Type} [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) (η : A₀.Point) (Ξ : IdealSheaf vk Ac.K)
    (Q : Set (ι → ℝ)) where
  Ξ₁ : IdealSheaf vk Ac.K
  Γ : Type
  [instFintypeCell : Fintype Γ]
  r : Γ → ι → ℝ
  ζ : Γ → Ac.Point
  C : ∀ γ, FramedSemistableRing (ζ γ)
  e : ∀ γ, (C γ).CoordIndex → ι → ℤ
  D : ℝ
  m : ℝ
  st : Ac.IsStableIdeal Ξ₁
  ref : IsLogRefinement Ac.F Ξ Ξ₁
  D_ge : 1 ≤ D
  m_pos : 0 < m
  m_lt : m * D ^ 3 < 1
  cell : ∀ γ, r γ ∈ Q ∧ IsGaussExtension ic μ (r γ) η (ζ γ) ∧ IsCenterOnModel Ac.F Ξ₁ (ζ γ) (C γ).R ∧
      ((C γ).s = 0 ∧ radical (C γ).R (Ac.boundaryIdeal (C γ).R) = radical (C γ).R {algebraMap k Ac.K (C γ).ϖ * ∏ j, (C γ).x' j}) ∧
      (∀ a, ∃ g, ∃ n : ι → ℤ, (C γ).coord a = ic g * ∏ b, μ b ^ n b) ∧
      (∀ l, if (C γ).isMultiplicative l then e γ l = 0 else ∃ g, (C γ).coord l = ic g * ∏ b, μ b ^ e γ l b) ∧
      ∃ l, ∀ α : PowerSeriesHom vk Ac.K Unit, (C γ).IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc (ζ γ) (fun _ => m) α
  cover : ∀ r' ∈ Q, ∀ ζ', IsGaussExtension ic μ r' η ζ' → ∃ γ, ζ'.HasCenter (C γ).R ∧
      ∀ l, D⁻¹ ≤ ∏ b, (r' b / r γ b) ^ e γ l b ∧ ∏ b, (r' b / r γ b) ^ e γ l b ≤ D
  S : Finset (ι → ℕ)
  J : (ι → ℕ) → IdealSheaf vk A₀.K
  n : ℕ
  S_ne : S.Nonempty
  J_st : ∀ d, A₀.IsStableIdeal (J d)
  hom : ∀ R ∈ Ac.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (monomialIdealSum A₀ Ac ic μ S J R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealMul Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R)
attribute [instance] CellDecomposition.instFintypeCell
section
variable {A₀ Ac : LocalizedFrame vk} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf vk Ac.K}
  {Q : Set (ι → ℝ)} (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (J₀ : IdealSheaf vk A₀.K)
def CubeModelAtGaussPoint (AU : LocalizedFrame vk) {υ : Type} (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (c : υ → ℝ) (η' : AU.Point) : Prop :=
  ∃ (I : IdealSheaf vk AU.K) (z : Subalgebra vk.integer AU.K), AU.IsStableIdeal I ∧ IsCenterOnModel AU.F I η' z ∧ HasLogCoordinates AU.boundaryIdeal z ∧
    IsPrincipalAt (pullback AU.variety (pullbackIdeal iU A₀.variety J₀)) z ∧ (∀ d ∈ X.S, IsPrincipalAt (pullback AU.variety (pullbackIdeal iU A₀.variety (X.J d))) z) ∧
    ∀ γ, ∃ (cp : ι ↪ υ) (κ : Ac.K →ₐ[k] AU.K) (ℓ : (X.C γ).CoordIndex → υ) (Fz : (X.C γ).CoordIndex → Prop),
      (∀ f, κ (ic f) = iU f) ∧ (∀ b, κ (μ b) = u (cp b) ∧ c (cp b) = X.r γ b) ∧ (∀ l, ℓ l ∉ Set.range cp) ∧
      (∃ l, Fz l ∧ X.D * c (ℓ l) ≤ 1 ∧ ∀ l', ¬ Fz l' → X.D ^ 2 * c (ℓ l) ≤ c (ℓ l')) ∧
      ∀ l (αc : PowerSeriesHom vk Ac.K Unit) (αU : PowerSeriesHom vk AU.K Unit), (X.C γ).IsCoordinateTranslation l αc →
        IsExtensionFixing κ (fun a : {a // a ∉ Set.range cp} => u a) αc αU →
        MapsCoeffsInto (rescaleBy (fun _ => u (ℓ l)) αU) z ∧ (∀ m ∈ monomials AU.boundaryIdeal z, ScalesByUnit z (rescaleBy (fun _ => u (ℓ l)) αU) m) ∧
        (Fz l → MovesVisibly z {m | ∃ a ∈ monomials AU.boundaryIdeal z, ∃ b ∈ monomials AU.boundaryIdeal z, m = a / b} (rescaleBy (fun _ => u (ℓ l)) αU))
def HasCoordinateTranslationData (A₁ : LocalizedFrame vk) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) : Prop :=
  ∃ (s : IdealSheaf vk A₁.K) (R : Subalgebra vk.integer A₁.K) (p₀ : A₁.K) (j : ℕ) (K₀ : IntermediateField k A₁.K) (χ : Fin j → A₁.K)
    (l P : List (LocalPresentation vk A₁.K)) (σ : X.Γ → FramedSemistableRing η₁) (α : ∀ γ, (σ γ).CoordIndex → PowerSeriesHom vk A₁.K Unit)
    (em : ∀ γ, (X.C γ).CoordIndex ↪ (σ γ).CoordIndex) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)) (τ : FramedSemistableRing η₁) (q : PowerSeriesHom vk A₁.K τ.CoordIndex),
    A₁.IsStableIdeal s ∧ IsCenterOnModel A₁.F s η₁ R ∧ A₁.boundaryIdeal R = span R {p₀} ∧ A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) ∧ (∀ x ∈ l, x ∈ P) ∧
    IsPrincipalAt (pullback A₁.variety (pullbackIdeal i₁ A₀.variety J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (pullback A₁.variety (pullbackIdeal i₁ A₀.variety (X.J d))) R) ∧
    Algebra.trdeg k K₀ ≤ A₀.degreeZeroTrdeg ∧
    CoordinateDirectionData K₀ χ η₁ R P (p₀ * ∏ a, v a) σ α (fun γ a => a ∈ Set.range (em γ)) X.D X.m τ q ∧
    (∀ i, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous A₁.F.G (χ i)) ∧ (K₀ : Set A₁.K) = A₁.F.G.pc 0 ∧
    ∀ γ, (∀ f, κ γ (ic f) = i₁ f) ∧ (∀ b, κ γ (μ b) = v (γ, b)) ∧
      ∀ a (αc : PowerSeriesHom vk Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc →
        IsExtensionFixing (κ γ) (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α γ (em γ a))
end
variable (vk)
def CoordinateTranslationDataExists : Prop := ∀ (A₀ Ac : LocalizedFrame vk) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBalls Ac Ξ ζ) → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : LocalizedFrame vk) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point), IsCube A₀ A₁ i₁ v (fun _ => 1) →
  IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ → HasCoordinateTranslationData X J₀ A₁ i₁ v η₁
def ExistsThetaCube (n : ℕ) : Prop := ∀ (A₀ Ac : LocalizedFrame vk) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  A₀.degreeZeroTrdeg ≤ n → GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBalls Ac Ξ ζ) →
  ∀ X : CellDecomposition A₀ Ac ic μ η Ξ Q, ∃ (υ : Type) (_ : Fintype υ) (N : υ → ℕ) (c : υ → ℝ),
    (∀ a, 0 < N a ∧ Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (AU : LocalizedFrame vk) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (η' : AU.Point), IsCube A₀ AU iU u N → IsGaussExtension iU u c η η' →
      CubeModelAtGaussPoint X J₀ AU iU u c η'
def CubeSquareResolves : Prop := ∀ (A₀ Ac : LocalizedFrame vk) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (υ : Type) [Fintype υ] (N : υ → ℕ) (c : υ → ℝ)
  (AU B : LocalizedFrame vk) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K) (η' : AU.Point),
  (∀ a, Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) → CubeSquare A₀ Ac AU B ic μ iU u N jc jU → IsGaussExtension iU u c η η' →
  CubeModelAtGaussPoint X J₀ AU iU u c η' → ∃ W, B.IsStableIdeal W ∧ ∀ r : ι → ℝ, (∀ b, Real.exp (-1) < r b ∧ r b < 1) → ∀ ζ,
    IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r c) η ζ →
    HasLogCoordinatesAtCenter B.F W ζ ∧ IsPrincipalAtCenter B.F W (pullbackIdeal (jc.comp ic) A₀.variety J₀) ζ ∧ (r ∈ Q → B.BallRadiusIsMonomialRoot (pullbackIdeal jc Ac.variety Ξ) W ζ)
def TorusMapsCoeffsIntoOfBasisTori : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j r : ℕ} (G : TorusGrading vk K j) (tor : LocalPresentation vk K) (K₀ : IntermediateField k K) (χ : Fin r → K)
  {σ : Fin r → Type} [∀ a, Finite (σ a)] (t : ∀ a, PowerSeriesHom vk K (σ a)) (x : ∀ a, σ a), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor → IsPurelyTranscendentalBy K₀.val χ →
  (∀ f ∈ K₀, f ∈ G.pc 0) → (∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G (χ a)) →
  (∀ a, (∀ f ∈ K₀, t a f = C f) ∧ ∀ a', t a (χ a') = if a' = a then C (χ a') * (1 + X (x a)) else C (χ a')) →
  ∀ (R : Subalgebra vk.integer K) (I : Set K), (∀ a, MapsCoeffsInto (t a) (span R I)) → MapsCoeffsInto tor.τ (span R I)
def TorusSplitsIntoHomogeneousTori : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) (tor : LocalPresentation vk K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor →
  ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation vk K), IsPurelyTranscendentalBy (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧ (∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G (χ a)) ∧
    (∀ a, IsTorusPresentation (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).HasGroupLaw ∧ (t a).T = 1 ∧
      (∀ η : SeminormPoint vk K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
      (∀ S R : Subalgebra vk.integer K, G.IsHomogeneousSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsInHenselization R S (t a).τ) ∧
      ∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f → ScalesByUnit (⊥ : Subalgebra vk.integer K) (t a).τ f) ∧
    ∀ R : Subalgebra vk.integer K, (∀ a, MapsCoeffsInto (t a).τ R) → MapsCoeffsInto tor.τ R ∧
      (∀ I : Set K, (∀ a, MapsCoeffsInto (t a).τ (span R I)) → MapsCoeffsInto tor.τ (span R I)) ∧
      ∀ x, (∀ a, ScalesByUnit R (t a).τ x) → ScalesByUnit R tor.τ x
def LogBallRingProperty : Prop := ∀ (A : LocalizedFrame vk) (t W : IdealSheaf vk A.K) (z : A.Point) (x y : Subalgebra vk.integer A.K) (σ : Type) [Fintype σ]
    (q : PowerSeriesHom vk A.K σ) (s : σ → A.K) (ε : σ → Bool) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.variety t → A.F.IsAdmissibleIdeal A.variety W → z ∈ A.F.tube A.variety →
    IsCenterOnModel A.F W z x → IsCenterOnModel A.F t z y → HasLogCoordinates A.boundaryIdeal x → HasLogCoordinates A.boundaryIdeal y → Dominates x y → IsTranslationBall vk q s ε → MapsCoeffsInto q y →
    (∀ i, if ε i then ∃ m ∈ monomials A.boundaryIdeal y, ∃ m' ∈ monomials A.boundaryIdeal y, s i = m / m' else s i ∈ y) →
    (∀ m ∈ monomials A.boundaryIdeal y, ScalesByUnit y q m) → m₁ ∈ monomials A.boundaryIdeal x →
    m₂ ∈ monomials A.boundaryIdeal x → m₁ / m₂ ∈ x → MapsCoeffsInto (rescaleBy (fun _ => m₁ / m₂) q) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ monomials A.boundaryIdeal x, ∃ b ∈ monomials A.boundaryIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleBy (fun _ => m₁ / m₂) q)) →
    A.BallRadiusIsMonomialRoot t W z
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
