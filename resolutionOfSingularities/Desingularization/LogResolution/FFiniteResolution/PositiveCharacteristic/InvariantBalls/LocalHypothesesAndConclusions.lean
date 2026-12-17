import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.DirectionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def IsGaussPoint (A : LocalizedFrame k) (η : A.Point) : Prop := η ∈ A.F.tube A.space ∧ A.c.IsGaussPoint η η

def IsInvariantUnderUnitBall (A : LocalizedFrame k) (s : IdealSheaf k A.K) (η : A.Point) : Prop := IsLogRegularAtCenter A.F s η ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J → A.IsDominatedAt s J η

structure CubeSquare (A₀ Ac AU B : LocalizedFrame k) {ι υ : Type} [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
    (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K) : Prop where
  cU : IsCube A₀ AU iU u N
  Bc : IsCube Ac B jc (fun a => jU (u a)) N
  BU : IsCube AU B jU (fun b => jc (μ b)) (fun _ => 1)
  B0 : IsCube A₀ B (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim (fun _ => 1) N)
  comm : ∀ f, jU (iU f) = jc (ic f)

structure LocalHypotheses (A₀ Ac : LocalizedFrame k) {ι : Type} [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) (η : A₀.Point) (Ξ : IdealSheaf k Ac.K)
    (J₀ : IdealSheaf k A₀.K) (Q : Set (ι → ℝ)) : Prop where
  cube : IsCube A₀ Ac ic μ fun _ => 1
  mem : η ∈ A₀.F.normalizedTube
  isG : IsGaussPoint A₀ η
  stΞ : Ac.IsStable Ξ
  stJ : A₀.IsStable J₀
  cpt : IsCompact Q
  ne : Q.Nonempty
  rng : ∀ r ∈ Q, ∀ b, Real.exp (-1) < r b ∧ r b < 1
  good : ∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → IsLogRegularAtCenter Ac.F Ξ ζ
  thk : η.R = ⊤ ∧ IsInvariantUnderEtaleBall η

def LocalConclusion (A₀ Ac : LocalizedFrame k) {ι : Type} [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) (η : A₀.Point) (Ξ : IdealSheaf k Ac.K)
    (J₀ : IdealSheaf k A₀.K) (Q : Set (ι → ℝ)) : Prop :=
  ∃ (υ : Type) (_ : Fintype υ) (N : υ → ℕ) (c : υ → ℝ), (∀ a, 0 < N a ∧ Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (AU B : LocalizedFrame k) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K),
      CubeSquare A₀ Ac AU B ic μ iU u N jc jU → ∃ W, B.IsStable W ∧ ∀ r : ι → ℝ, (∀ b, Real.exp (-1) < r b ∧ r b < 1) → ∀ ζ,
        IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r c) η ζ →
        IsLogRegularAtCenter B.F W ζ ∧ IsPrincipalAtCenter B.F W (pullbackIdeal (jc.comp ic) A₀.space J₀) ζ ∧ (r ∈ Q → B.HasBallRadius (pullbackIdeal jc Ac.space Ξ) W ζ)

def monomialIdealSum (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (D : Finset (ι → ℕ))
    (J : (ι → ℕ) → IdealSheaf k A.K) : IdealSheaf k B.K :=
  fun R => spanIn R (⋃ d ∈ D, (fun g => g * ∏ b, v b ^ d b) '' pullbackIdeal i A.space (J d) R)
variable (k)

def ExistsStableIdealOfDominatedBlowupChartPoint : Prop := ∀ (A : LocalizedFrame k) (s : IdealSheaf k A.K) (R₀ z : Subalgebra k A.K) (l : List (LocalPresentation k A.K)) (T : Set A.K) (j p : A.K),
  A.IsStable s → R₀ ∈ normalizedBlowup A.space s → A.c.IsPresentationWordAt R₀ l → T.Finite → T ⊆ R₀ → A.boundaryIdeal R₀ = spanIn R₀ {p} →
  (∃ n : ℕ, p ^ n ∈ spanIn R₀ T) → (∀ q ∈ l, Preserves q.τ (spanIn R₀ T)) → j ∈ T → j ≠ 0 → z ∈ spec (normalizedBlowupChart R₀ T j) →
  Dominates z R₀ → ∃ I, A.IsStable I ∧ z ∈ normalizedBlowup A.space I

def ChainMembersAtGaussPoint : Prop := ∀ (A : LocalizedFrame k) (s : IdealSheaf k A.K) (η : A.Point) (R : Subalgebra k A.K) (l : List (LocalPresentation k A.K)) (p : A.K),
  A.IsStable s → IsGaussPoint A η → A.idealNorm A.F.π η < 1 → IsCenterOnBlowup A.F s η R → A.c.IsPresentationWordAt R (A.c.tor :: l) → A.boundaryIdeal R = spanIn R {p} →
  (∀ q ∈ l, ¬ IsUnitIn R q.T) → IsPoint R ∧ IsLocalizationOf R η.R ∧ p ∈ nonUnitsIn R ∧ IsUnitIn η.R p ∧
    (IsInvariantUnderUnitPolydisc η A.c.tor.τ ∧ Preserves A.c.tor.τ R ∧ ∃ S ≤ R, A.F.G.IsGradedSubalgebra S ∧ IsFractionSubalgebra S) ∧
    ∀ q ∈ l, (∃ S, IsFamily η R S q) ∧ Preserves q.τ R ∧ ∀ m ∈ monomials A.boundaryIdeal R, IsUnitMultiple R q.τ m

def UnitRadiusInvariantUnderUnitBall : Prop := ∀ (A : LocalizedFrame k) (s : IdealSheaf k A.K) (η : A.Point) (R : Subalgebra k A.K), A.IsStable s → IsGaussPoint A η → IsCenterOnBlowup A.F s η R →
  (∃ m ∈ A.c.M, ∃ q ∈ m.presentationsAt R, IsUnitIn R q.T) → IsInvariantUnderUnitBall A s η

def GaussPointsOfCubes : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
  (∀ z ∈ B.F.tube B.space, ∀ w η ζ, IsRestriction i z w → A.c.IsGaussPoint w η → B.c.IsGaussPoint z ζ → IsGaussExtension i v (fun a => z.v (v a)) η ζ) ∧
  (∀ η ζ (c : ι → ℝ), η ∈ A.F.tube A.space → (∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1) → IsGaussExtension i v c η ζ →
    ζ ∈ B.F.tube B.space ∧ (IsGaussPoint A η → IsGaussPoint B ζ) ∧ ∀ s, A.F.IsAdmissibleIdeal A.space s → IsInvariantUnderUnitBall A s η → IsInvariantUnderUnitBall B (pullbackIdeal i A.space s) ζ)

def CentersOnCubesAndBlowups : Prop := (∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ z ∈ B.F.tube B.space, ∀ w y y' p, IsRestriction i z w → IsCenterOnBlowup A.F s w y →
    IsCenterOnBlowup B.F (pullbackIdeal i A.space s) z y' → A.boundaryIdeal y = spanIn y {p} → B.boundaryIdeal y' = spanIn y' {i p} ∧
    y' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (i '' (y : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a))))) ∧
  ∀ (A : LocalizedFrame k) (s a b : IdealSheaf k A.K) (w : A.Point) (y y' : Subalgebra k A.K) (f g : A.K), A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space a →
    A.F.IsAdmissibleIdeal A.space b → w ∈ A.F.tube A.space → IsCenterOnBlowup A.F s w y → IsCenterOnBlowup A.F (mulIdeal s (addIdeal a b)) w y' → pullback A.space a y = spanIn y {f} →
    pullback A.space b y = spanIn y {g} → w.v f ≤ w.v g → y' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((y : Set A.K) ∪ {f / g})))

def HomogeneousComponentsOfStableIdeal : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ Ξ, B.IsStable Ξ → ∃ (D : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf k A.K) (n : ℕ), D.Nonempty ∧
    (∀ d, A.IsStable (J d)) ∧ ∀ R ∈ B.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (monomialIdealSum A B i v D J R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (mulIdeal Ξ (principalIdeal ((∏ b, v b) ^ n)) R)

def CubeUniqueUpToRelabelling : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ (B' : LocalizedFrame k) (i' : A.K →ₐ[k] B'.K) (ι' : Type) [Fintype ι'] (v' : ι' → B'.K) (e : ι ≃ ι'),
    IsCube A B' i' v' (fun a => N (e.symm a)) → ∃ κ : B.K ≃ₐ[k] B'.K, (∀ f, κ (i f) = i' f) ∧ (∀ a, κ (v a) = v' (e a)) ∧
    ∀ s, B.IsStable s → ∃ s', B'.IsStable s' ∧ ∀ (ζ : B.Point) (ζ' : B'.Point), IsRestriction (κ : B.K →ₐ[k] B'.K) ζ' ζ →
      IsInvariantUnderUnitBall B s ζ → IsInvariantUnderUnitBall B' s' ζ'

def NormContinuousAlongGaussPoints : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ η ∈ A.F.tube A.space, ∀ ζ : (ι → ℝ) → B.Point,
    let S := {c : ι → ℝ | ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1};
    (∀ c ∈ S, IsGaussExtension i v c η (ζ c)) → (∀ J, IsCoherentIdeal B.space J → ContinuousOn (fun c => B.idealNorm J (ζ c)) S) ∧
    ∀ s, B.F.IsAdmissibleIdeal B.space s → {R | ∃ c ∈ S, IsCenterOnBlowup B.F s (ζ c) R}.Finite

def ExistsCellDecomposition : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ) →
  ∃ (Ξ₁ : IdealSheaf k Ac.K) (Γ : Type) (_ : Fintype Γ) (r : Γ → ι → ℝ) (ζ : Γ → Ac.Point) (C : ∀ γ, LogRegularLocalRing (ζ γ))
    (e : ∀ γ, (C γ).CoordinateIndex → ι → ℤ) (D m : ℝ), Ac.IsStable Ξ₁ ∧ IsLogRefinement Ac.F Ξ Ξ₁ ∧ 1 ≤ D ∧ 0 < m ∧ m * D ^ 3 < 1 ∧
    (∀ γ, r γ ∈ Q ∧ IsGaussExtension ic μ (r γ) η (ζ γ) ∧ IsCenterOnBlowup Ac.F Ξ₁ (ζ γ) (C γ).R ∧
      radicalIn (C γ).R (Ac.boundaryIdeal (C γ).R) = radicalIn (C γ).R {∏ i, (C γ).x i} ∧
      (∀ a, ∃ g, ∃ n : ι → ℤ, (C γ).coord a = ic g * ∏ b, μ b ^ n b) ∧
      (∀ l, if (C γ).isLogCoord l then e γ l = 0 else ∃ g, (C γ).coord l = ic g * ∏ b, μ b ^ e γ l b) ∧
      ∃ l, ∀ α : PowerSeriesHom k Ac.K Unit, (C γ).IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc (ζ γ) (fun _ => m) α) ∧
    ∀ r' ∈ Q, ∀ ζ', IsGaussExtension ic μ r' η ζ' → ∃ γ, ζ'.HasCenterOn (C γ).R ∧
      ∀ l, D⁻¹ ≤ ∏ b, (r' b / r γ b) ^ e γ l b ∧ ∏ b, (r' b / r γ b) ^ e γ l b ≤ D

def NormConstantOnBallIff : Prop := ∀ (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (w : A.Point) (x y : Subalgebra k A.K) (c : LogCoordinates y (A.boundaryIdeal y))
  (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → w ∈ A.F.tube A.space →
  IsCenterOnBlowup A.F W w x → IsCenterOnBlowup A.F t w y → Dominates x y → IsConstantCoeffSection τ → IsLogTaylorTranslation c 1 τ → 0 ≤ r → r ≤ 1 →
  (ballSup A.F t W r w ≤ A.idealNorm W w ↔ IsBallInUnitBall A.boundaryIdeal τ x w r) ∧
  ∀ W' x', A.F.IsAdmissibleIdeal A.space W' → IsCenterOnBlowup A.F W' w x' → IsLogBlowupPoint A.boundaryIdeal x x' → (IsBallInUnitBall A.boundaryIdeal τ x' w r ↔ IsBallInUnitBall A.boundaryIdeal τ x w r)

structure RhoCriteria : Prop where
  iff : ∀ (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    (A.HasBallRadius t W z ↔ ∃ x y, IsCenterOnBlowup A.F W z x ∧ IsCenterOnBlowup A.F t z y ∧ IsLogRegular A.boundaryIdeal x ∧ IsLogRegular A.boundaryIdeal y ∧ Dominates x y ∧
      ∃ m₁ ∈ monomials A.boundaryIdeal x, ∃ m₂ ∈ monomials A.boundaryIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (ballSup A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁))
  ref : ∀ (A : LocalizedFrame k) (t t' W : IdealSheaf k A.K) (z : A.Point) y y', A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space t' → A.F.IsAdmissibleIdeal A.space W →
    z ∈ A.F.tube A.space → IsCenterOnBlowup A.F t z y → IsCenterOnBlowup A.F t' z y' → IsLogRegular A.boundaryIdeal y → IsLogBlowupPoint A.boundaryIdeal y y' → A.HasBallRadius t' W z → A.HasBallRadius t W z
  ring : ∀ (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (z : A.Point) (x y : Subalgebra k A.K) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (m₁ m₂ : A.K), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    IsCenterOnBlowup A.F W z x → IsCenterOnBlowup A.F t z y → IsLogRegular A.boundaryIdeal x → Dominates x y → IsConstantCoeffSection τ → IsLogTaylorTranslation c 1 τ → m₁ ∈ monomials A.boundaryIdeal x →
    m₂ ∈ monomials A.boundaryIdeal x → m₁ / m₂ ∈ x → Preserves (rescaleFamily (fun _ => m₁ / m₂) τ) x →
    (∃ M : Set A.K, (∀ m ∈ M, ∃ a ∈ monomials A.boundaryIdeal x, ∃ b ∈ monomials A.boundaryIdeal x, m = a / b) ∧ MovesVisibly x M (rescaleFamily (fun _ => m₁ / m₂) τ)) →
    A.HasBallRadius t W z
  trans : ∀ (A : LocalizedFrame k) (t W J : IdealSheaf k A.K) (z ζ : A.Point), A.IsStable t → A.IsStable W → A.IsStable J → z ∈ A.F.tube A.space → A.c.IsGaussPoint z ζ →
    (IsLogRegularAtCenter A.F W ζ → IsPrincipalAtCenter A.F W J ζ → A.IsDominatedAt W J z) ∧ (A.HasBallRadius t W ζ → A.HasBallRadius t W z)

def StableBlowupOrdersMonomials : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N → ∀ (s : IdealSheaf k A.K) (y : Subalgebra k A.K) (S : Finset B.K), A.IsStable s → y ∈ normalizedBlowup A.space s →
    (∀ f ∈ S, ∃ a ∈ monomials A.boundaryIdeal y, ∃ b ∈ monomials A.boundaryIdeal y, ∃ n : ι → ℤ, f = i a / i b * ∏ t, v t ^ n t) →
    ∃ I, B.IsStable I ∧ ∀ y' : Subalgebra k B.K, IsLocalSubalgebra y' → (∃ R ∈ B.space, Dominates y' R) → Dominates y' (y.map i) →
      (∃ T ⊆ monomials B.boundaryIdeal y', T.Finite ∧ pullback B.space I y' = spanIn y' T) ∧
      (IsPrincipalAt (pullback B.space I) y' → ∀ f ∈ S, ∀ g ∈ S, f / g ∈ y' ∨ g / f ∈ y')

def LocalConclusionMonomial : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∃ r ∈ Q, ∃ ζ, IsGaussExtension ic μ r η ζ ∧ IsInvariantUnderUnitBall Ac Ξ ζ) → LocalConclusion A₀ Ac ic μ η Ξ J₀ Q

def LocalConclusionNonMonomial (n : ℕ) : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q, A₀.effectiveDim ≤ n →
  LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ) → LocalConclusion A₀ Ac ic μ η Ξ J₀ Q
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
