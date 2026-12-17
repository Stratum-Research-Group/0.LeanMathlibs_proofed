import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FramesAndCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.PointwiseToGerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.ResolutionAndLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex variableBound cubeVariables)
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace LocalizedFrame
variable (A : LocalizedFrame vk)
noncomputable abbrev logNorm (J : IdealSheaf vk A.K) (w : A.Point) : ℝ := Real.log (A.idealNorm J w)
abbrev BoundsIdealAt (I J : IdealSheaf vk A.K) (w : A.Point) : Prop := ModelBoundsIdealAt A.F I J w
abbrev EquivalentAt (I I' : IdealSheaf vk A.K) (w : A.Point) : Prop := PointwiseEquivalent A.F I I' w
abbrev unitIdeal : IdealSheaf vk A.K := fun R => (R : Set A.K)
def BallRadiusIsMonomialRoot (t W : IdealSheaf vk A.K) (z : A.Point) : Prop :=
  ∃ x ∈ normalizedBlowup A.variety W, z.HasCenter x ∧ HasLogCoordinates A.boundaryIdeal x ∧ ∃ y ∈ normalizedBlowup A.variety t, Dominates x y ∧
    ∃ m₁ ∈ monomials A.boundaryIdeal x, ∃ m₂ ∈ monomials A.boundaryIdeal x, ∃ N : ℕ, 0 < N ∧ HasLogTaylorExpansion A.boundaryIdeal y fun _ τ =>
      ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        ((∀ f ∈ pullback A.variety W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ A.idealNorm W w) ↔
          r ^ N * w.v m₂ ≤ w.v m₁)
def ExistsBoundingIdealNearClass : Prop := ∀ w ∈ A.F.normalizedTube, ∀ J, A.IsStableIdeal J → ∃ I, A.IsStableIdeal I ∧ ∀ w' ∈ A.levelSet w, HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt I J) w'
def ExistsNearbyBoundingIdealOfRank (s : ℕ) : Prop := ∀ (Z Ψ : IdealSheaf vk A.K) (C : Set A.Point), A.IsStableIdeal Z → A.IsStableIdeal Ψ → C ⊆ A.F.normalizedTube →
  (∀ z ∈ C, A.BoundsIdealAt Z Ψ z) →
  (∀ z ∈ C, ∃ a : Fin (s + 1) → IdealSheaf vk A.K, (∀ l, A.IsStableIdeal (a l) ∧ A.BoundsIdealAt Z (a l) z) ∧
    LinearIndependent ℚ fun l => A.logNorm (a l) z) →
  ∃ Z', A.IsStableIdeal Z' ∧ (∀ z ∈ C, HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt Z' Ψ) z) ∧ ∀ w ∈ A.F.normalizedTube, A.BoundsIdealAt Z Ψ w → A.EquivalentAt Z' Z w
def ExistsNearbyBoundingIdeal : Prop := ∀ (Z Ψ : IdealSheaf vk A.K), A.IsStableIdeal Z → A.IsStableIdeal Ψ →
  ∃ Z', A.IsStableIdeal Z' ∧ ∀ z ∈ A.F.normalizedTube, A.BoundsIdealAt Z Ψ z → HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt Z' Ψ) z ∧ A.EquivalentAt Z' Z z
theorem existsNearbyBoundingIdealOfRank_of_existsNearbyBoundingIdeal (h : A.ExistsNearbyBoundingIdeal) (s : ℕ) : A.ExistsNearbyBoundingIdealOfRank s := by
  intro Z Ψ C hZ hΨ hC hsee _
  obtain ⟨Z', h1, h2⟩ := h Z Ψ hZ hΨ
  exact ⟨Z', h1, fun z hz => (h2 z (hC hz) (hsee z hz)).1, fun w hw hs => (h2 w hw hs).2⟩
def AbhyankarInequality : Prop := ∀ w ∈ A.F.normalizedTube, ∀ (r : ℕ) (a b : Fin r → IdealSheaf vk A.K), (∀ l, A.IsStableIdeal (a l) ∧ A.IsStableIdeal (b l)) →
  LinearIndependent ℚ (fun l => A.logNorm (a l) w - A.logNorm (b l) w) → r ≤ A.degreeZeroTrdeg + A.rank + 1
def PatchingForFamilies : Prop := ∀ (n : ℕ) (K₀ : Set A.Point) (K : Fin n → Set A.Point) (a b I s₀ : IdealSheaf vk A.K) (s : Fin n → IdealSheaf vk A.K)
  (x' x : ℝ), A.IsStableIdeal a → A.IsStableIdeal b → A.IsStableIdeal I → A.IsStableIdeal s₀ → (∀ l, A.IsStableIdeal (s l)) → x' < x → K₀ ⊆ A.F.normalizedTube → (∀ l, K l ⊆ A.F.normalizedTube) →
  (∀ w ∈ K₀, HasNormalizedTubeNeighborhood A.F (fun u => A.BoundsIdealAt s₀ a u ∧ A.BoundsIdealAt s₀ b u) w) →
  (∀ l, ∀ w ∈ K l, HasNormalizedTubeNeighborhood A.F (fun u => A.BoundsIdealAt (s l) a u ∧ A.BoundsIdealAt (s l) b u) w) →
  (∀ l, ∀ w ∈ K l, A.logNorm a w - A.logNorm b w ≤ x → w ∈ K₀ ∧ HasNormalizedTubeNeighborhood A.F (A.EquivalentAt (s l) s₀) w) →
  let POut : IdealSheaf vk A.K → Set A.Point → IdealSheaf vk A.K → Prop := fun s K t => A.IsStableIdeal t ∧ ∀ w ∈ K,
    HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt t I) w ∧ HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt t s) w ∧ (HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt s I) w → HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt s t) w)
  ∃ (t₀ : IdealSheaf vk A.K) (t : Fin n → IdealSheaf vk A.K), POut s₀ K₀ t₀ ∧
    ∀ l, POut (s l) (K l) (t l) ∧ ∀ w ∈ K l, A.logNorm a w - A.logNorm b w ≤ x' → HasNormalizedTubeNeighborhood A.F (A.EquivalentAt (t l) t₀) w
def ExistsCubeModelOfBallRadius : Prop := ∀ (t W : IdealSheaf vk A.K) (K₀ : Set A.Point), A.IsStableIdeal t → A.IsStableIdeal W → K₀ ⊆ A.F.normalizedTube →
  (∀ z ∈ K₀, A.BoundsIdealAt t A.unitIdeal z ∧ A.BallRadiusIsMonomialRoot t W z) →
  ∃ (N : ℕ) (α α₁ : ℝ), 0 < N ∧ -(N : ℝ) < α ∧ α < α₁ ∧ α₁ < -1 ∧
    ∀ (B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] [Unique ι] (v : ι → B.K),
      IsCube A B i v (fun _ => N) → ∃ X, B.IsStableIdeal X ∧ ∀ u ∈ B.F.normalizedTube, ∀ z, IsRestriction i u z →
        let l := Real.log (u.v (v default));
        (z ∈ K₀ → α ≤ l → B.BoundsIdealAt X (pullbackIdeal i A.variety t) u) ∧
        (A.BoundsIdealAt t A.unitIdeal z → -1 ≤ l → B.EquivalentAt X (pullbackIdeal i A.variety t) u) ∧
        (z ∈ K₀ → α ≤ l → l ≤ α₁ → B.EquivalentAt X (pullbackIdeal i A.variety W) u)
def PatchingAlongSlice : Prop := ∀ (B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] [Unique ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ (a b J s₁ s₂ : IdealSheaf vk A.K) (M : ℕ) (Ξ : IdealSheaf vk B.K), A.IsStableIdeal a → A.IsStableIdeal b → A.IsStableIdeal J → A.IsStableIdeal s₁ →
  A.IsStableIdeal s₂ → 0 < M → B.IsStableIdeal Ξ → ∃ r, A.IsStableIdeal r ∧ ∀ w ∈ A.F.normalizedTube,
    let t := (A.logNorm a w - A.logNorm b w) / M
    let Ov : B.Point → Prop := fun u => u ∈ B.F.normalizedTube ∧ IsRestriction i u w ∧ Real.log (u.v (v default)) = t;
    -(N default : ℝ) ≤ t → t ≤ 0 →
    (∀ u, Ov u → B.BoundsIdealAt Ξ (pullbackIdeal i A.variety a) u ∧ B.BoundsIdealAt Ξ (pullbackIdeal i A.variety b) u ∧ B.BoundsIdealAt Ξ (pullbackIdeal i A.variety J) u) →
    A.BoundsIdealAt r J w ∧ ∀ s, (s = s₁ ∨ s = s₂) → A.BoundsIdealAt s a w → A.BoundsIdealAt s b w →
      (∀ u, Ov u → B.EquivalentAt Ξ (pullbackIdeal i A.variety s) u) → A.EquivalentAt r s w
end LocalizedFrame

namespace CubeSystem
variable (Y : CubeSystem vk)
def LiesOverClass (w : (Y.A ∅).Point) {S : Finset VariableIndex} (z : (Y.A S).Point) : Prop :=
  z ∈ (Y.A S).F.normalizedTube ∧ ∃ w' ∈ (Y.A ∅).levelSet w, IsRestriction (Y.i (Finset.empty_subset S)) z w'
noncomputable def logCoordinate {S : Finset VariableIndex} (v : VariableIndex) (hv : v ∈ S) (z : (Y.A S).Point) : ℝ := Real.log (z.v (Y.μ v hv))
def LocalCubeRefinement : Prop := ∀ (i : ℕ) (w : (Y.A ∅).Point) (Ξ : IdealSheaf vk (Y.A (cubeVariables i)).K) (J₀ : IdealSheaf vk (Y.A ∅).K)
    (Q : Set (cubeVariables i → ℝ)) (B : ValuationSpaceFamilies.ValuationSpaceTower.LogBox), w ∈ (Y.A ∅).F.normalizedTube → (Y.A _).IsStableIdeal Ξ → (Y.A _).IsStableIdeal J₀ →
  IsCompact Q → Q.Nonempty → (∀ r ∈ Q, ∀ v, -1 < r v ∧ r v < 0) →
  (∀ z : (Y.A (cubeVariables i)).Point, Y.LiesOverClass w z → (fun v : cubeVariables i => Y.logCoordinate v.1 v.2 z) ∈ Q →
     HasNormalizedTubeNeighborhood (Y.A _).F ((Y.A _).BoundsIdealAt Ξ (Y.A _).unitIdeal) z) →
  ∃ (U : Finset VariableIndex) (c : VariableIndex → ℝ) (W : IdealSheaf vk (Y.A (cubeVariables i ∪ U)).K), (Y.A _).IsStableIdeal W ∧
    (∀ u ∈ U, u.isRight ∧ -variableBound u < c u ∧ c u < 0) ∧
    ∀ z : (Y.A (cubeVariables i ∪ U)).Point, Y.LiesOverClass w z → (∀ u (hu : u ∈ U), Y.logCoordinate u (Finset.mem_union_right _ hu) z = c u) →
      (∀ l (hl : Sum.inl l ∈ cubeVariables i), B.lo l ≤ Y.logCoordinate _ (Finset.mem_union_left U hl) z ∧
         Y.logCoordinate _ (Finset.mem_union_left U hl) z ≤ B.hi l) →
      (Y.A _).BoundsIdealAt W (pullbackIdeal (Y.i (Finset.empty_subset _)) (Y.A ∅).variety J₀) z ∧
      ((fun v : cubeVariables i => Y.logCoordinate v.1 (Finset.mem_union_left U v.2) z) ∈ Q →
         (Y.A _).BallRadiusIsMonomialRoot (pullbackIdeal (Y.i Finset.subset_union_left) (Y.A (cubeVariables i)).variety Ξ) W z)
end CubeSystem

variable (vk)
def LocalCubeRefinementOfDimLe (n : ℕ) : Prop := ∀ Y : CubeSystem vk, (Y.A ∅).degreeZeroTrdeg ≤ n → Y.LocalCubeRefinement
def ExistsBoundingIdealNearClassOfDimLe (n : ℕ) : Prop := ∀ (A : LocalizedFrame vk) (m : ℕ), A.degreeZeroTrdeg ≤ n → A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m 0 → A.ExistsBoundingIdealNearClass
def ExistsNearbyBoundingIdealOfRankOfCodim : Prop := ∀ (A : LocalizedFrame vk) (m s : ℕ), A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m s → A.ExistsNearbyBoundingIdealOfRank s
def ExistsNearbyBoundingIdealForAllFrames : Prop := ∀ A : LocalizedFrame vk, A.ExistsNearbyBoundingIdeal
theorem existsNearbyBoundingIdealOfRankOfCodim_of_forAllFrames (h : ExistsNearbyBoundingIdealForAllFrames vk) : ExistsNearbyBoundingIdealOfRankOfCodim vk := fun A _ s _ _ => A.existsNearbyBoundingIdealOfRank_of_existsNearbyBoundingIdeal (h A) s
def PatchingForFamiliesOfCodim : Prop := ∀ (A : LocalizedFrame vk) (m : ℕ), A.CodimLE m → A.ExtendsEquivalenceBelowCodim m → A.PatchingForFamilies
def ExistsCubeModelOfBallRadiusOfCodim : Prop := ∀ (A : LocalizedFrame vk) (m : ℕ), A.CodimLE m → A.ExtendsEquivalenceBelowCodim m → A.ExistsCubeModelOfBallRadius
def PatchingAlongSliceForAllFrames : Prop := ∀ A : LocalizedFrame vk, A.PatchingAlongSlice
def AbhyankarInequalityForAllFrames : Prop := ∀ A : LocalizedFrame vk, A.AbhyankarInequality
def HasCodimDimAddRank : Prop := ∀ A : LocalizedFrame vk, A.CodimLE (A.degreeZeroTrdeg + A.rank)
def ExtensionPropertyOfDimLe (n : ℕ) : Prop := ∀ A : LocalizedFrame vk, A.degreeZeroTrdeg ≤ n → A.ExtendsEquivalenceOnSector
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
