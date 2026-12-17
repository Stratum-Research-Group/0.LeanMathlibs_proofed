import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateDirections
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def IsGaussPoint (A : LocalizedFrame vk) (η : A.Point) : Prop := η ∈ A.F.tube A.variety ∧ A.c.IsGaussPoint η η

def IsInvariantUnderUnitBalls (A : LocalizedFrame vk) (s : IdealSheaf vk A.K) (η : A.Point) : Prop := HasLogCoordinatesAtCenter A.F s η ∧ ∀ J, A.F.IsAdmissibleIdeal A.variety J → A.BoundsIdealAt s J η

structure CubeSquare (A₀ Ac AU B : LocalizedFrame vk) {ι υ : Type} [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
    (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K) : Prop where
  cU : IsCube A₀ AU iU u N
  Bc : IsCube Ac B jc (fun a => jU (u a)) N
  BU : IsCube AU B jU (fun b => jc (μ b)) (fun _ => 1)
  B0 : IsCube A₀ B (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim (fun _ => 1) N)
  comm : ∀ f, jU (iU f) = jc (ic f)

structure GaussPointLocalData (A₀ Ac : LocalizedFrame vk) {ι : Type} [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) (η : A₀.Point) (Ξ : IdealSheaf vk Ac.K)
    (J₀ : IdealSheaf vk A₀.K) (Q : Set (ι → ℝ)) : Prop where
  cube : IsCube A₀ Ac ic μ fun _ => 1
  mem : η ∈ A₀.F.normalizedTube
  isG : IsGaussPoint A₀ η
  stΞ : Ac.IsStableIdeal Ξ
  stJ : A₀.IsStableIdeal J₀
  cpt : IsCompact Q
  ne : Q.Nonempty
  rng : ∀ r ∈ Q, ∀ b, Real.exp (-1) < r b ∧ r b < 1
  good : ∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → HasLogCoordinatesAtCenter Ac.F Ξ ζ

def GaussPointLocalConclusion (A₀ Ac : LocalizedFrame vk) {ι : Type} [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) (η : A₀.Point) (Ξ : IdealSheaf vk Ac.K)
    (J₀ : IdealSheaf vk A₀.K) (Q : Set (ι → ℝ)) : Prop :=
  ∃ (υ : Type) (_ : Fintype υ) (N : υ → ℕ) (c : υ → ℝ), (∀ a, 0 < N a ∧ Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (AU B : LocalizedFrame vk) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K),
      CubeSquare A₀ Ac AU B ic μ iU u N jc jU → ∃ W, B.IsStableIdeal W ∧ ∀ r : ι → ℝ, (∀ b, Real.exp (-1) < r b ∧ r b < 1) → ∀ ζ,
        IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r c) η ζ →
        HasLogCoordinatesAtCenter B.F W ζ ∧ IsPrincipalAtCenter B.F W (pullbackIdeal (jc.comp ic) A₀.variety J₀) ζ ∧ (r ∈ Q → B.BallRadiusIsMonomialRoot (pullbackIdeal jc Ac.variety Ξ) W ζ)

def monomialIdealSum (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (D : Finset (ι → ℕ))
    (J : (ι → ℕ) → IdealSheaf vk A.K) : IdealSheaf vk B.K :=
  fun R => span R (⋃ d ∈ D, (fun g => g * ∏ b, v b ^ d b) '' pullbackIdeal i A.variety (J d) R)
variable (vk)

def PreservedIdealFromStableIdeal : Prop := ∀ (A : LocalizedFrame vk) (s : IdealSheaf vk A.K) (R₀ z : Subalgebra vk.integer A.K) (l : List (LocalPresentation vk A.K)) (T : Set A.K) (j p : A.K),
  A.IsStableIdeal s → R₀ ∈ normalizedBlowup A.variety s → A.c.IsPresentationWordAt R₀ l → T.Finite → T ⊆ R₀ → A.boundaryIdeal R₀ = span R₀ {p} →
  (∃ n : ℕ, p ^ n ∈ span R₀ T) → (∀ q ∈ l, MapsCoeffsInto q.τ (span R₀ T)) → j ∈ T → j ≠ 0 → z ∈ spec (normalizedBlowupChart R₀ T j) →
  Dominates z R₀ → ∃ I, A.IsStableIdeal I ∧ z ∈ normalizedBlowup A.variety I

def ChainDataAtGaussPoint : Prop := ∀ (A : LocalizedFrame vk) (s : IdealSheaf vk A.K) (η : A.Point) (R : Subalgebra vk.integer A.K) (l : List (LocalPresentation vk A.K)) (p : A.K),
  A.IsStableIdeal s → IsGaussPoint A η → A.idealNorm A.F.π η < 1 → IsCenterOnModel A.F s η R → A.c.IsPresentationWordAt R (A.c.tor :: l) → A.boundaryIdeal R = span R {p} →
  (∀ q ∈ l, ¬ IsUnitIn R q.T) → IsPoint R ∧ IsLocalizationOf R η.R ∧ p ∈ nonunitsIn R ∧ IsUnitIn η.R p ∧
    (IsInvariantUnderUnitPolydisc η A.c.tor.τ ∧ MapsCoeffsInto A.c.tor.τ R ∧ ∃ S ≤ R, A.F.G.IsHomogeneousSubalgebra S ∧ IsFractionSubalgebra S) ∧
    ∀ q ∈ l, (∃ S, IsFamilyAt η R S q) ∧ MapsCoeffsInto q.τ R ∧ ∀ m ∈ monomials A.boundaryIdeal R, ScalesByUnit R q.τ m

def GaussPointInvariantOfUnitRadius : Prop := ∀ (A : LocalizedFrame vk) (s : IdealSheaf vk A.K) (η : A.Point) (R : Subalgebra vk.integer A.K), A.IsStableIdeal s → IsGaussPoint A η → IsCenterOnModel A.F s η R →
  (∃ m ∈ A.c.M, ∃ q ∈ m.presentationsAt R, IsUnitIn R q.T) → IsInvariantUnderUnitBalls A s η

def GaussPointsOfCubes : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
  (∀ z ∈ B.F.tube B.variety, ∀ w η ζ, IsRestriction i z w → A.c.IsGaussPoint w η → B.c.IsGaussPoint z ζ → IsGaussExtension i v (fun a => z.v (v a)) η ζ) ∧
  (∀ η ζ (c : ι → ℝ), η ∈ A.F.tube A.variety → (∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1) → IsGaussExtension i v c η ζ →
    ζ ∈ B.F.tube B.variety ∧ (IsGaussPoint A η → IsGaussPoint B ζ) ∧ ∀ s, A.F.IsAdmissibleIdeal A.variety s → IsInvariantUnderUnitBalls A s η → IsInvariantUnderUnitBalls B (pullbackIdeal i A.variety s) ζ)

def CenterMemSpecNormalizationOnCubeAndBlowup : Prop := (∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.variety s → ∀ z ∈ B.F.tube B.variety, ∀ w y y' p, IsRestriction i z w → IsCenterOnModel A.F s w y →
    IsCenterOnModel B.F (pullbackIdeal i A.variety s) z y' → A.boundaryIdeal y = span y {p} → B.boundaryIdeal y' = span y' {i p} ∧
    y' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (y : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a))))) ∧
  ∀ (A : LocalizedFrame vk) (s a b : IdealSheaf vk A.K) (w : A.Point) (y y' : Subalgebra vk.integer A.K) (f g : A.K), A.F.IsAdmissibleIdeal A.variety s → A.F.IsAdmissibleIdeal A.variety a →
    A.F.IsAdmissibleIdeal A.variety b → w ∈ A.F.tube A.variety → IsCenterOnModel A.F s w y → IsCenterOnModel A.F (idealMul s (idealAdd a b)) w y' → pullback A.variety a y = span y {f} →
    pullback A.variety b y = span y {g} → w.v f ≤ w.v g → y' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((y : Set A.K) ∪ {f / g})))

def StableIdealHomogeneousComponents : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ Ξ, B.IsStableIdeal Ξ → ∃ (D : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf vk A.K) (n : ℕ), D.Nonempty ∧
    (∀ d, A.IsStableIdeal (J d)) ∧ ∀ R ∈ B.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (monomialIdealSum A B i v D J R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealMul Ξ (principalIdeal ((∏ b, v b) ^ n)) R)

def CubeUniqueUpToRelabelling : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ (B' : LocalizedFrame vk) (i' : A.K →ₐ[k] B'.K) (ι' : Type) [Fintype ι'] (v' : ι' → B'.K) (e : ι ≃ ι'),
    IsCube A B' i' v' (fun a => N (e.symm a)) → ∃ κ : B.K ≃ₐ[k] B'.K, (∀ f, κ (i f) = i' f) ∧ (∀ a, κ (v a) = v' (e a)) ∧
    ∀ s, B.IsStableIdeal s → ∃ s', B'.IsStableIdeal s' ∧ ∀ (ζ : B.Point) (ζ' : B'.Point), IsRestriction (κ : B.K →ₐ[k] B'.K) ζ' ζ →
      IsInvariantUnderUnitBalls B s ζ → IsInvariantUnderUnitBalls B' s' ζ'

def NormsContinuousAlongGaussPoints : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ η ∈ A.F.tube A.variety, ∀ ζ : (ι → ℝ) → B.Point,
    let S := {c : ι → ℝ | ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1};
    (∀ c ∈ S, IsGaussExtension i v c η (ζ c)) → (∀ J, IsCoherentIdealSheaf B.variety J → ContinuousOn (fun c => B.idealNorm J (ζ c)) S) ∧
    ∀ s, B.F.IsAdmissibleIdeal B.variety s → {R | ∃ c ∈ S, IsCenterOnModel B.F s (ζ c) R}.Finite

def ExistsCellDecomposition : Prop := ∀ (A₀ Ac : LocalizedFrame vk) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBalls Ac Ξ ζ) →
  ∃ (Ξ₁ : IdealSheaf vk Ac.K) (Γ : Type) (_ : Fintype Γ) (r : Γ → ι → ℝ) (ζ : Γ → Ac.Point) (C : ∀ γ, FramedSemistableRing (ζ γ))
    (e : ∀ γ, (C γ).CoordIndex → ι → ℤ) (D m : ℝ), Ac.IsStableIdeal Ξ₁ ∧ IsLogRefinement Ac.F Ξ Ξ₁ ∧ 1 ≤ D ∧ 0 < m ∧ m * D ^ 3 < 1 ∧
    (∀ γ, r γ ∈ Q ∧ IsGaussExtension ic μ (r γ) η (ζ γ) ∧ IsCenterOnModel Ac.F Ξ₁ (ζ γ) (C γ).R ∧
      ((C γ).s = 0 ∧ radical (C γ).R (Ac.boundaryIdeal (C γ).R) = radical (C γ).R {algebraMap k Ac.K (C γ).ϖ * ∏ j, (C γ).x' j}) ∧
      (∀ a, ∃ g, ∃ n : ι → ℤ, (C γ).coord a = ic g * ∏ b, μ b ^ n b) ∧
      (∀ l, if (C γ).isMultiplicative l then e γ l = 0 else ∃ g, (C γ).coord l = ic g * ∏ b, μ b ^ e γ l b) ∧
      ∃ l, ∀ α : PowerSeriesHom vk Ac.K Unit, (C γ).IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc (ζ γ) (fun _ => m) α) ∧
    ∀ r' ∈ Q, ∀ ζ', IsGaussExtension ic μ r' η ζ' → ∃ γ, ζ'.HasCenter (C γ).R ∧
      ∀ l, D⁻¹ ≤ ∏ b, (r' b / r γ b) ^ e γ l b ∧ ∏ b, (r' b / r γ b) ^ e γ l b ≤ D

def NormConstantOnBallIff : Prop := ∀ (A : LocalizedFrame vk) (t W : IdealSheaf vk A.K) (w : A.Point) (x y : Subalgebra vk.integer A.K) (c : LogCoordinates y (A.boundaryIdeal y))
  (τ : PowerSeriesHom vk A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ), A.F.IsAdmissibleIdeal A.variety t → A.F.IsAdmissibleIdeal A.variety W → w ∈ A.F.tube A.variety →
  IsCenterOnModel A.F W w x → IsCenterOnModel A.F t w y → Dominates x y → IsDeformationMap τ → IsLogTranslation c 1 τ → 0 ≤ r → r ≤ 1 →
  (supNormOnBall A.F t W r w ≤ A.idealNorm W w ↔ IsBallInUnitBall A.boundaryIdeal τ x w r) ∧
  ∀ W' x', A.F.IsAdmissibleIdeal A.variety W' → IsCenterOnModel A.F W' w x' → IsPointOfLogBlowup A.boundaryIdeal x x' → (IsBallInUnitBall A.boundaryIdeal τ x' w r ↔ IsBallInUnitBall A.boundaryIdeal τ x w r)

structure RhoCharacterization : Prop where
  iff : ∀ (A : LocalizedFrame vk) (t W : IdealSheaf vk A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.variety t → A.F.IsAdmissibleIdeal A.variety W → z ∈ A.F.tube A.variety →
    (A.BallRadiusIsMonomialRoot t W z ↔ ∃ x y, IsCenterOnModel A.F W z x ∧ IsCenterOnModel A.F t z y ∧ HasLogCoordinates A.boundaryIdeal x ∧ HasLogCoordinates A.boundaryIdeal y ∧ Dominates x y ∧
      ∃ m₁ ∈ monomials A.boundaryIdeal x, ∃ m₂ ∈ monomials A.boundaryIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (supNormOnBall A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁))
  ref : ∀ (A : LocalizedFrame vk) (t t' W : IdealSheaf vk A.K) (z : A.Point) y y', A.F.IsAdmissibleIdeal A.variety t → A.F.IsAdmissibleIdeal A.variety t' → A.F.IsAdmissibleIdeal A.variety W →
    z ∈ A.F.tube A.variety → IsCenterOnModel A.F t z y → IsCenterOnModel A.F t' z y' → HasLogCoordinates A.boundaryIdeal y → IsPointOfLogBlowup A.boundaryIdeal y y' → A.BallRadiusIsMonomialRoot t' W z → A.BallRadiusIsMonomialRoot t W z
  ring : ∀ (A : LocalizedFrame vk) (t W : IdealSheaf vk A.K) (z : A.Point) (x y : Subalgebra vk.integer A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom vk A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.variety t → A.F.IsAdmissibleIdeal A.variety W → z ∈ A.F.tube A.variety →
    IsCenterOnModel A.F W z x → IsCenterOnModel A.F t z y → HasLogCoordinates A.boundaryIdeal x → Dominates x y → IsDeformationMap τ → IsLogTranslation c 1 τ → m₁ ∈ monomials A.boundaryIdeal x →
    m₂ ∈ monomials A.boundaryIdeal x → m₁ / m₂ ∈ x → MapsCoeffsInto (rescaleBy (fun _ => m₁ / m₂) τ) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ monomials A.boundaryIdeal x, ∃ b ∈ monomials A.boundaryIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleBy (fun _ => m₁ / m₂) τ)) →
    A.BallRadiusIsMonomialRoot t W z
  trans : ∀ (A : LocalizedFrame vk) (t W J : IdealSheaf vk A.K) (z ζ : A.Point), A.IsStableIdeal t → A.IsStableIdeal W → A.IsStableIdeal J → z ∈ A.F.tube A.variety → A.c.IsGaussPoint z ζ →
    (HasLogCoordinatesAtCenter A.F W ζ → IsPrincipalAtCenter A.F W J ζ → A.BoundsIdealAt W J z) ∧ (A.BallRadiusIsMonomialRoot t W ζ → A.BallRadiusIsMonomialRoot t W z)

def StableBlowupOrdersMonomials : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ (s : IdealSheaf vk A.K) (y : Subalgebra vk.integer A.K) (S : Finset B.K), A.IsStableIdeal s → y ∈ normalizedBlowup A.variety s →
    (∀ f ∈ S, ∃ a ∈ monomials A.boundaryIdeal y, ∃ b ∈ monomials A.boundaryIdeal y, ∃ n : ι → ℤ, f = i a / i b * ∏ t, v t ^ n t) →
    ∃ I, B.IsStableIdeal I ∧ ∀ y' : Subalgebra vk.integer B.K, IsLocalSubalgebra y' → (∃ R ∈ B.variety, Dominates y' R) → Dominates y' (y.map (i.restrictScalars vk.integer)) →
      (∃ T ⊆ monomials B.boundaryIdeal y', T.Finite ∧ pullback B.variety I y' = span y' T) ∧
      (IsPrincipalAt (pullback B.variety I) y' → ∀ f ∈ S, ∀ g ∈ S, f / g ∈ y' ∨ g / f ∈ y')

def LocalConclusionOfMonomialPoint : Prop := ∀ (A₀ Ac : LocalizedFrame vk) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q → (∃ r ∈ Q, ∃ ζ, IsGaussExtension ic μ r η ζ ∧ IsInvariantUnderUnitBalls Ac Ξ ζ) → GaussPointLocalConclusion A₀ Ac ic μ η Ξ J₀ Q

def LocalConclusionOfNoMonomialPoint (n : ℕ) : Prop := ∀ (A₀ Ac : LocalizedFrame vk) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q, A₀.degreeZeroTrdeg ≤ n →
  GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBalls Ac Ξ ζ) → GaussPointLocalConclusion A₀ Ac ic μ η Ξ J₀ Q
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
