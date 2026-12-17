import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LocalizedFrames
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable logRadiusBound cubeVariables)
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace LocalizedFrame
variable (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
noncomputable abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.logNorm (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) : ℝ := Real.log (A.idealNorm J w)
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.ModelBoundsTaylorNorm (I J : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) : Prop := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.ModelBoundsTaylorNorm A.F I J w
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.BoundsMutually (I I' : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) : Prop := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.BoundsMutually A.F I I' w
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.unitIdeal : Desingularization.LogRegularModels.IdealSheaf k A.K := fun R => (R : Set A.K)
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.HasTaylorRadiusFormula (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (z : A.Point) : Prop :=
  ∃ x ∈ Desingularization.LogRegularModels.normalizedBlowup A.space W, z.HasCenter x ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal x ∧ ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space t, Desingularization.LogRegularModels.Dominates x y ∧
    ∃ m₁ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, ∃ N : ℕ, 0 < N ∧ HasLogTaylorExpansion A.uniformizerIdeal y fun _ τ =>
      ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        ((∀ f ∈ Desingularization.LogRegularModels.pullback A.space W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ A.idealNorm W w) ↔
          r ^ N * w.v m₂ ≤ w.v m₁)
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.HasLocalDominatingModels : Prop := ∀ w ∈ A.F.link, ∀ J, A.IsStable J → ∃ I, A.IsStable I ∧ ∀ w' ∈ A.levelSet w, HasNeighborhoodOnLink A.F (A.ModelBoundsTaylorNorm I J) w'
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.ExistsRefinementOfRank (s : ℕ) : Prop := ∀ (Z Ψ : Desingularization.LogRegularModels.IdealSheaf k A.K) (C : Set A.Point), A.IsStable Z → A.IsStable Ψ → C ⊆ A.F.link →
  (∀ z ∈ C, A.ModelBoundsTaylorNorm Z Ψ z) →
  (∀ z ∈ C, ∃ a : Fin (s + 1) → Desingularization.LogRegularModels.IdealSheaf k A.K, (∀ l, A.IsStable (a l) ∧ A.ModelBoundsTaylorNorm Z (a l) z) ∧
    LinearIndependent ℚ fun l => A.logNorm (a l) z) →
  ∃ Z', A.IsStable Z' ∧ (∀ z ∈ C, HasNeighborhoodOnLink A.F (A.ModelBoundsTaylorNorm Z' Ψ) z) ∧ ∀ w ∈ A.F.link, A.ModelBoundsTaylorNorm Z Ψ w → A.BoundsMutually Z' Z w
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.AbhyankarInequality : Prop := ∀ w ∈ A.F.link, ∀ (r : ℕ) (a b : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K), (∀ l, A.IsStable (a l) ∧ A.IsStable (b l)) →
  LinearIndependent ℚ (fun l => A.logNorm (a l) w - A.logNorm (b l) w) → r ≤ A.effectiveDim + A.rank
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.ExistsPatchingFamily : Prop := ∀ (n : ℕ) (K₀ : Set A.Point) (K : Fin n → Set A.Point) (a b I s₀ : Desingularization.LogRegularModels.IdealSheaf k A.K) (s : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K)
  (x' x : ℝ), A.IsStable a → A.IsStable b → A.IsStable I → A.IsStable s₀ → (∀ l, A.IsStable (s l)) → x' < x → K₀ ⊆ A.F.link → (∀ l, K l ⊆ A.F.link) →
  (∀ w ∈ K₀, HasNeighborhoodOnLink A.F (fun u => A.ModelBoundsTaylorNorm s₀ a u ∧ A.ModelBoundsTaylorNorm s₀ b u) w) →
  (∀ l, ∀ w ∈ K l, HasNeighborhoodOnLink A.F (fun u => A.ModelBoundsTaylorNorm (s l) a u ∧ A.ModelBoundsTaylorNorm (s l) b u) w) →
  (∀ l, ∀ w ∈ K l, A.logNorm a w - A.logNorm b w ≤ x → w ∈ K₀ ∧ HasNeighborhoodOnLink A.F (A.BoundsMutually (s l) s₀) w) →
  let POut : Desingularization.LogRegularModels.IdealSheaf k A.K → Set A.Point → Desingularization.LogRegularModels.IdealSheaf k A.K → Prop := fun s K t => A.IsStable t ∧ ∀ w ∈ K,
    HasNeighborhoodOnLink A.F (A.ModelBoundsTaylorNorm t I) w ∧ HasNeighborhoodOnLink A.F (A.ModelBoundsTaylorNorm t s) w ∧ (HasNeighborhoodOnLink A.F (A.ModelBoundsTaylorNorm s I) w → HasNeighborhoodOnLink A.F (A.ModelBoundsTaylorNorm s t) w)
  ∃ (t₀ : Desingularization.LogRegularModels.IdealSheaf k A.K) (t : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K), POut s₀ K₀ t₀ ∧
    ∀ l, POut (s l) (K l) (t l) ∧ ∀ w ∈ K l, A.logNorm a w - A.logNorm b w ≤ x' → HasNeighborhoodOnLink A.F (A.BoundsMutually (t l) t₀) w
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.ExistsModelOnAnnulus : Prop := ∀ (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (K₀ : Set A.Point), A.IsStable t → A.IsStable W → K₀ ⊆ A.F.link →
  (∀ z ∈ K₀, A.ModelBoundsTaylorNorm t A.unitIdeal z ∧ A.HasTaylorRadiusFormula t W z) →
  ∃ (N : ℕ) (α α₁ : ℝ), 0 < N ∧ -(N : ℝ) < α ∧ α < α₁ ∧ α₁ < -1 ∧
    ∀ (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] [Unique ι] (v : ι → B.K),
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun _ => N) → ∃ X, B.IsStable X ∧ ∀ u ∈ B.F.link, ∀ z, IsRestriction i u z →
        let l := Real.log (u.v (v default));
        (z ∈ K₀ → α ≤ l → B.ModelBoundsTaylorNorm X (pullAlong i A.space t) u) ∧
        (A.ModelBoundsTaylorNorm t A.unitIdeal z → -1 ≤ l → B.BoundsMutually X (pullAlong i A.space t) u) ∧
        (z ∈ K₀ → α ≤ l → l ≤ α₁ → B.BoundsMutually X (pullAlong i A.space W) u)
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.ExistsPatchOnSlice : Prop := ∀ (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] [Unique ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ (a b J s₁ s₂ : Desingularization.LogRegularModels.IdealSheaf k A.K) (M : ℕ) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K), A.IsStable a → A.IsStable b → A.IsStable J → A.IsStable s₁ →
  A.IsStable s₂ → 0 < M → B.IsStable Ξ → ∃ r, A.IsStable r ∧ ∀ w ∈ A.F.link,
    let t := (A.logNorm a w - A.logNorm b w) / M
    let Ov : B.Point → Prop := fun u => u ∈ B.F.link ∧ IsRestriction i u w ∧ Real.log (u.v (v default)) = t;
    -(N default : ℝ) ≤ t → t ≤ 0 →
    (∀ u, Ov u → B.ModelBoundsTaylorNorm Ξ (pullAlong i A.space a) u ∧ B.ModelBoundsTaylorNorm Ξ (pullAlong i A.space b) u ∧ B.ModelBoundsTaylorNorm Ξ (pullAlong i A.space J) u) →
    A.ModelBoundsTaylorNorm r J w ∧ ∀ s, (s = s₁ ∨ s = s₂) → A.ModelBoundsTaylorNorm s a w → A.ModelBoundsTaylorNorm s b w →
      (∀ u, Ov u → B.BoundsMutually Ξ (pullAlong i A.space s) u) → A.BoundsMutually r s w
end LocalizedFrame

namespace CubeSystem
variable (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k)
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem.LiesOverClass (w : (Y.A ∅).Point) {S : Finset Desingularization.Patching.Variable} (z : (Y.A S).Point) : Prop :=
  z ∈ (Y.A S).F.link ∧ ∃ w' ∈ (Y.A ∅).levelSet w, IsRestriction (Y.i (Finset.empty_subset S)) z w'
noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem.logNormCoord {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable) (hv : v ∈ S) (z : (Y.A S).Point) : ℝ := Real.log (z.v (Y.μ v hv))
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem.ExistsLocalRadiusModel : Prop := ∀ (i : ℕ) (w : (Y.A ∅).Point) (Ξ : Desingularization.LogRegularModels.IdealSheaf k (Y.A (Desingularization.Patching.cubeVariables i)).K) (J₀ : Desingularization.LogRegularModels.IdealSheaf k (Y.A ∅).K)
    (Q : Set (Desingularization.Patching.cubeVariables i → ℝ)) (B : Desingularization.Patching.UniformizationData.LogBox), w ∈ (Y.A ∅).F.link → (Y.A _).IsStable Ξ → (Y.A _).IsStable J₀ →
  IsCompact Q → Q.Nonempty → (∀ r ∈ Q, ∀ v, -1 < r v ∧ r v < 0) →
  (∀ z : (Y.A (Desingularization.Patching.cubeVariables i)).Point, Y.LiesOverClass w z → (fun v : Desingularization.Patching.cubeVariables i => Y.logNormCoord v.1 v.2 z) ∈ Q →
     HasNeighborhoodOnLink (Y.A _).F ((Y.A _).ModelBoundsTaylorNorm Ξ (Y.A _).unitIdeal) z) →
  ∃ (U : Finset Desingularization.Patching.Variable) (c : Desingularization.Patching.Variable → ℝ) (W : Desingularization.LogRegularModels.IdealSheaf k (Y.A (Desingularization.Patching.cubeVariables i ∪ U)).K), (Y.A _).IsStable W ∧
    (∀ u ∈ U, u.isRight ∧ -Desingularization.Patching.logRadiusBound u < c u ∧ c u < 0) ∧
    ∀ z : (Y.A (Desingularization.Patching.cubeVariables i ∪ U)).Point, Y.LiesOverClass w z → (∀ u (hu : u ∈ U), Y.logNormCoord u (Finset.mem_union_right _ hu) z = c u) →
      (∀ l (hl : Sum.inl l ∈ Desingularization.Patching.cubeVariables i), B.lo l ≤ Y.logNormCoord _ (Finset.mem_union_left U hl) z ∧
         Y.logNormCoord _ (Finset.mem_union_left U hl) z ≤ B.hi l) →
      (Y.A _).ModelBoundsTaylorNorm W (pullAlong (Y.i (Finset.empty_subset _)) (Y.A ∅).space J₀) z ∧
      ((fun v : Desingularization.Patching.cubeVariables i => Y.logNormCoord v.1 (Finset.mem_union_left U v.2) z) ∈ Q →
         (Y.A _).HasTaylorRadiusFormula (pullAlong (Y.i Finset.subset_union_left) (Y.A (Desingularization.Patching.cubeVariables i)).space Ξ) W z)
end CubeSystem

variable (k)
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalRadiusModelUpToDim (n : ℕ) : Prop := ∀ Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k, (Y.A ∅).effectiveDim ≤ n → Y.ExistsLocalRadiusModel
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.HasLocalDominatingModelsUpToDim (n : ℕ) : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m : ℕ), A.effectiveDim ≤ n → A.CodimLE m → A.ExistsIdealSeeingOfSmaller m 0 → A.HasLocalDominatingModels
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRefinementOfSmallerCodim : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m s : ℕ), A.CodimLE m → A.ExistsIdealSeeingOfSmaller m s → A.ExistsRefinementOfRank s
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchingFamilyOfLowerCodim : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m : ℕ), A.CodimLE m → A.ExistsIdealSeeingOfLowerCodim m → A.ExistsPatchingFamily
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m : ℕ), A.CodimLE m → A.ExistsIdealSeeingOfLowerCodim m → A.ExistsModelOnAnnulus
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchOnSliceForAllFrames : Prop := ∀ A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k, A.ExistsPatchOnSlice
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AbhyankarInequalityForAllFrames : Prop := ∀ A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k, A.AbhyankarInequality
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CodimLeDimAddRank : Prop := ∀ A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k, A.CodimLE (A.effectiveDim + A.rank)
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalRefinementUpToDim (n : ℕ) : Prop := ∀ A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k, A.effectiveDim ≤ n → A.ExistsIdealSeeingOnRegion
end Desingularization.SemistableReduction.Cubes
