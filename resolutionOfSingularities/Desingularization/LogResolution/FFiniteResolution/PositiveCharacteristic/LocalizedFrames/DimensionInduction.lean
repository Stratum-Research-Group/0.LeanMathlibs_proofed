import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.Frame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PolydiscInvariance
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.PointwiseTowerGerms
import Desingularization.LocalUniformization.ResolutionAndUniformization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable logBound cubeVariables)
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace LocalizedFrame
variable (A : LocalizedFrame k)
noncomputable abbrev logIdealNorm (J : IdealSheaf k A.K) (w : A.Point) : ℝ := Real.log (A.idealNorm J w)
abbrev IsDominatedAt (I J : IdealSheaf k A.K) (w : A.Point) : Prop := ModelControlsIdealAt A.F I J w
abbrev IsEquivalentAt (I I' : IdealSheaf k A.K) (w : A.Point) : Prop := SeeEachOther A.F I I' w
abbrev oneIdeal : IdealSheaf k A.K := fun R => (R : Set A.K)
def HasBallRadius (t W : IdealSheaf k A.K) (z : A.Point) : Prop :=
  ∃ x ∈ normalizedBlowup A.space W, z.HasCenterOn x ∧ IsLogRegular A.boundaryIdeal x ∧ ∃ y ∈ normalizedBlowup A.space t, Dominates x y ∧
    ∃ m₁ ∈ monomials A.boundaryIdeal x, ∃ m₂ ∈ monomials A.boundaryIdeal x, ∃ N : ℕ, 0 < N ∧ HasTaylorFamily A.boundaryIdeal y fun _ τ =>
      ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        ((∀ f ∈ pullback A.space W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ A.idealNorm W w) ↔
          r ^ N * w.v m₂ ≤ w.v m₁)
def IsAdmissible : Prop := ∀ w ∈ A.F.tube A.space, ∀ η, A.c.IsGaussPoint w η → η.R = ⊤ ∧ LocalCubeCharts.IsInvariantUnderEtaleBall η
def HasIrrationalLevel (w : A.Point) : Prop := ∃ a b, A.IsStable a ∧ A.IsStable b ∧ Irrational (A.logIdealNorm a w - A.logIdealNorm b w)
def HasRelativeResolutionOnWall : Prop := ∀ (a₀ b₀ : IdealSheaf k A.K) (x₀ : ℝ), A.IsStable a₀ → A.IsStable b₀ → Irrational x₀ →
  CubeVariables.ResolutionPredicates.ExtendsModelFromRegionOn A.F A.c {w ∈ A.F.normalizedTube | A.logIdealNorm a₀ w - A.logIdealNorm b₀ w = x₀}
def HasCharts : Prop := ∀ w ∈ A.F.normalizedTube, A.HasIrrationalLevel w → ∀ J, A.IsStable J → ∃ I, A.IsStable I ∧ ∀ w' ∈ A.levelSet w, IsEventuallyOnNormalizedTube A.F (A.IsDominatedAt I J) w'
def ExistsIdealSeeingNear (s : ℕ) : Prop := ∀ (Z Ψ : IdealSheaf k A.K) (C : Set A.Point), A.IsStable Z → A.IsStable Ψ → C ⊆ A.F.normalizedTube →
  (∀ z ∈ C, A.IsDominatedAt Z Ψ z) →
  (∀ z ∈ C, ∃ a : Fin (s + 2) → IdealSheaf k A.K, (∀ l, A.IsStable (a l) ∧ A.IsDominatedAt Z (a l) z) ∧
    LinearIndependent ℚ fun l => A.logIdealNorm (a l) z) →
  ∃ Z', A.IsStable Z' ∧ (∀ z ∈ C, IsEventuallyOnNormalizedTube A.F (A.IsDominatedAt Z' Ψ) z) ∧ ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt Z Ψ w → A.IsEquivalentAt Z' Z w
def AbhyankarInequality : Prop := ∀ w ∈ A.F.normalizedTube, ∀ (r : ℕ) (a b : Fin r → IdealSheaf k A.K), (∀ l, A.IsStable (a l) ∧ A.IsStable (b l)) →
  LinearIndependent ℚ (fun l => A.logIdealNorm (a l) w - A.logIdealNorm (b l) w) → r ≤ A.effectiveDim + A.rank
def ExistsSeeingIdealFamily : Prop := ∀ (n : ℕ) (K₀ : Set A.Point) (K : Fin n → Set A.Point) (a b I s₀ : IdealSheaf k A.K) (s : Fin n → IdealSheaf k A.K)
  (x' x : ℝ), A.IsStable a → A.IsStable b → A.IsStable I → A.IsStable s₀ → (∀ l, A.IsStable (s l)) → x' < x → K₀ ⊆ A.F.normalizedTube → (∀ l, K l ⊆ A.F.normalizedTube) →
  (∀ w ∈ K₀, IsEventuallyOnNormalizedTube A.F (fun u => A.IsDominatedAt s₀ a u ∧ A.IsDominatedAt s₀ b u) w) →
  (∀ l, ∀ w ∈ K l, IsEventuallyOnNormalizedTube A.F (fun u => A.IsDominatedAt (s l) a u ∧ A.IsDominatedAt (s l) b u) w) →
  (∀ l, ∀ w ∈ K l, A.logIdealNorm a w - A.logIdealNorm b w ≤ x → w ∈ K₀ ∧ IsEventuallyOnNormalizedTube A.F (A.IsEquivalentAt (s l) s₀) w) →
  let POut : IdealSheaf k A.K → Set A.Point → IdealSheaf k A.K → Prop := fun s K t => A.IsStable t ∧ ∀ w ∈ K,
    IsEventuallyOnNormalizedTube A.F (A.IsDominatedAt t I) w ∧ IsEventuallyOnNormalizedTube A.F (A.IsDominatedAt t s) w ∧ (IsEventuallyOnNormalizedTube A.F (A.IsDominatedAt s I) w → IsEventuallyOnNormalizedTube A.F (A.IsDominatedAt s t) w)
  ∃ (t₀ : IdealSheaf k A.K) (t : Fin n → IdealSheaf k A.K), POut s₀ K₀ t₀ ∧
    ∀ l, POut (s l) (K l) (t l) ∧ ∀ w ∈ K l, A.logIdealNorm a w - A.logIdealNorm b w ≤ x' → IsEventuallyOnNormalizedTube A.F (A.IsEquivalentAt (t l) t₀) w
def ExistsCubeIdealOfBallRadius : Prop := ∀ (t W : IdealSheaf k A.K) (K₀ : Set A.Point), A.IsStable t → A.IsStable W → K₀ ⊆ A.F.normalizedTube →
  (∀ z ∈ K₀, A.IsDominatedAt t A.oneIdeal z ∧ A.HasBallRadius t W z) →
  ∃ (N : ℕ) (α α₁ : ℝ), 0 < N ∧ -(N : ℝ) < α ∧ α < α₁ ∧ α₁ < -1 ∧
    ∀ (B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] [Unique ι] (v : ι → B.K),
      IsCube A B i v (fun _ => N) → ∃ X, B.IsStable X ∧ ∀ u ∈ B.F.normalizedTube, ∀ z, IsRestriction i u z →
        let l := Real.log (u.v (v default));
        (z ∈ K₀ → α ≤ l → B.IsDominatedAt X (pullbackIdeal i A.space t) u) ∧
        (A.IsDominatedAt t A.oneIdeal z → -1 ≤ l → B.IsEquivalentAt X (pullbackIdeal i A.space t) u) ∧
        (z ∈ K₀ → α ≤ l → l ≤ α₁ → B.IsEquivalentAt X (pullbackIdeal i A.space W) u)
def SliceDescent : Prop := ∀ (B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] [Unique ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ (a b J s₁ s₂ : IdealSheaf k A.K) (M : ℕ) (Ξ : IdealSheaf k B.K), A.IsStable a → A.IsStable b → A.IsStable J → A.IsStable s₁ →
  A.IsStable s₂ → 0 < M → B.IsStable Ξ → ∃ r, A.IsStable r ∧ ∀ w ∈ A.F.normalizedTube,
    let t := (A.logIdealNorm a w - A.logIdealNorm b w) / M
    let Ov : B.Point → Prop := fun u => u ∈ B.F.normalizedTube ∧ IsRestriction i u w ∧ Real.log (u.v (v default)) = t;
    -(N default : ℝ) ≤ t → t ≤ 0 →
    (∀ u, Ov u → B.IsDominatedAt Ξ (pullbackIdeal i A.space a) u ∧ B.IsDominatedAt Ξ (pullbackIdeal i A.space b) u ∧ B.IsDominatedAt Ξ (pullbackIdeal i A.space J) u) →
    A.IsDominatedAt r J w ∧ ∀ s, (s = s₁ ∨ s = s₂) → A.IsDominatedAt s a w → A.IsDominatedAt s b w →
      (∀ u, Ov u → B.IsEquivalentAt Ξ (pullbackIdeal i A.space s) u) → A.IsEquivalentAt r s w
end LocalizedFrame

namespace CubeSystem
variable (Y : CubeSystem k)
def LiesOverClass (w : (Y.A ∅).Point) {S : Finset Variable} (z : (Y.A S).Point) : Prop :=
  z ∈ (Y.A S).F.normalizedTube ∧ ∃ w' ∈ (Y.A ∅).levelSet w, IsRestriction (Y.i (Finset.empty_subset S)) z w'
noncomputable def logCoord {S : Finset Variable} (v : Variable) (hv : v ∈ S) (z : (Y.A S).Point) : ℝ := Real.log (z.v (Y.μ v hv))
def HasLocalCubeCovering : Prop := ∀ (i : ℕ) (w : (Y.A ∅).Point) (Ξ : IdealSheaf k (Y.A (cubeVariables i)).K) (J₀ : IdealSheaf k (Y.A ∅).K)
    (Q : Set (cubeVariables i → ℝ)) (B : CubeVariables.ValuationSpaceTower.LogBox), w ∈ (Y.A ∅).F.normalizedTube → (Y.A _).IsStable Ξ → (Y.A _).IsStable J₀ →
  IsCompact Q → Q.Nonempty → (∀ r ∈ Q, ∀ v, -1 < r v ∧ r v < 0) →
  (∀ z : (Y.A (cubeVariables i)).Point, Y.LiesOverClass w z → (fun v : cubeVariables i => Y.logCoord v.1 v.2 z) ∈ Q →
     IsEventuallyOnNormalizedTube (Y.A _).F ((Y.A _).IsDominatedAt Ξ (Y.A _).oneIdeal) z) →
  ∃ (U : Finset Variable) (c : Variable → ℝ) (W : IdealSheaf k (Y.A (cubeVariables i ∪ U)).K), (Y.A _).IsStable W ∧
    (∀ u ∈ U, u.isRight ∧ -logBound u < c u ∧ c u < 0) ∧
    ∀ z : (Y.A (cubeVariables i ∪ U)).Point, Y.LiesOverClass w z → (∀ u (hu : u ∈ U), Y.logCoord u (Finset.mem_union_right _ hu) z = c u) →
      (∀ l (hl : Sum.inl l ∈ cubeVariables i), B.lo l ≤ Y.logCoord _ (Finset.mem_union_left U hl) z ∧
         Y.logCoord _ (Finset.mem_union_left U hl) z ≤ B.hi l) →
      (Y.A _).IsDominatedAt W (pullbackIdeal (Y.i (Finset.empty_subset _)) (Y.A ∅).space J₀) z ∧
      ((fun v : cubeVariables i => Y.logCoord v.1 (Finset.mem_union_left U v.2) z) ∈ Q →
         (Y.A _).HasBallRadius (pullbackIdeal (Y.i Finset.subset_union_left) (Y.A (cubeVariables i)).space Ξ) W z)
end CubeSystem

variable (k)
def HasLocalCubeCoveringOfDimLE (n : ℕ) : Prop := ∀ Y : CubeSystem k, (Y.A ∅).effectiveDim ≤ n → (Y.A ∅).IsAdmissible → Y.HasLocalCubeCovering
def HasChartsOfEffectiveDimLE (n : ℕ) : Prop := ∀ (A : LocalizedFrame k) (m : ℕ), A.effectiveDim ≤ n → A.IsAdmissible → A.HasCodimLE m → A.ResolvedForSmaller m 0 → A.HasCharts
def StrictDecreaseOfSmallerCodim : Prop := ∀ (A : LocalizedFrame k) (m s : ℕ), A.HasCodimLE m → A.ResolvedForSmaller m s → A.ExistsIdealSeeingNear s
def PrincipalFamilyOfLowerCodim : Prop := ∀ (A : LocalizedFrame k) (m : ℕ), A.HasCodimLE m → A.ResolvedInLowerCodim m → A.ExistsSeeingIdealFamily
def SliceConditionOfLowerCodim : Prop := ∀ (A : LocalizedFrame k) (m : ℕ), A.HasCodimLE m → A.ResolvedInLowerCodim m → A.ExistsCubeIdealOfBallRadius
def PrincipalSliceForAll : Prop := ∀ A : LocalizedFrame k, A.SliceDescent
def RankLEForAll : Prop := ∀ A : LocalizedFrame k, A.AbhyankarInequality
def HasCodimLEEffectiveDimAddRank : Prop := ∀ A : LocalizedFrame k, A.HasCodimLE (A.effectiveDim + A.rank)
def ResolutionOfRankSuccResolution : Prop := ∀ (A : LocalizedFrame k) (m : ℕ), A.HasCodimLE m →
  (∀ B : LocalizedFrame k, B.IsAdmissible → B.effectiveDim = A.effectiveDim → B.rank = A.rank + 1 → B.HasCodimLE m → B.HasRelativeResolutionOnWall) → A.HasRelativeResolution
def HasRelativeResolutionOfEffectiveDimLE (n : ℕ) : Prop := ∀ A : LocalizedFrame k, A.effectiveDim ≤ n → A.HasRelativeResolution
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
