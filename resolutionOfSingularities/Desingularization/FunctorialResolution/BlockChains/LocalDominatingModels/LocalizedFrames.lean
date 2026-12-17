import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.FunctorialResolution.BlockChains.Patching.LogBlowupHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame (k : Type u) [Field k] where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra k K]
  j : ℕ
  F : Desingularization.LogRegularModels.TorusInvariantPair k K j
  c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X
  pp : IsPrincipalUniformizer F
attribute [instance] _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.instField _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.instAlgebra

variable {k : Type u} [Field k]
namespace LocalizedFrame
variable (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.space : Desingularization.LogRegularModels.Model k A.K := A.F.X
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.Point : Type u := Desingularization.LogRegularModels.SeminormPoint k A.K
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.uniformizerIdeal : Desingularization.LogRegularModels.IdealSheaf k A.K := Desingularization.LogRegularModels.pullback A.F.X A.F.π
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.IsStable (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop := A.c.IsStable A.F.X J
noncomputable abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.idealNorm (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) : ℝ := Desingularization.LogRegularModels.idealNorm A.F.X J w
noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.effectiveDim : ℕ := A.F.G.effectiveDim.toNat
noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.rank : ℕ := A.F.G.torusRank
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.CodimLE (m : ℕ) : Prop := ∀ w ∈ A.F.tube A.F.X, A.c.CodimLE A.F.X w m
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.ExistsIdealSeeingOnRegion [Desingularization.PerfectBaseField k] : Prop := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.ExistsIdealSeeingOnRegion A.F A.c
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.levelSet (w : A.Point) : Set A.Point := {w' ∈ A.F.link | ∀ J, A.IsStable J → A.idealNorm J w' = A.idealNorm J w}
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.ExistsIdealSeeingOfLowerCodim [Desingularization.PerfectBaseField k] (m : ℕ) : Prop := ∀ (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m' : ℕ), B.effectiveDim = A.effectiveDim → m' + 1 = m → B.CodimLE m' → B.ExistsIdealSeeingOnRegion
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.ExistsIdealSeeingOfSmaller [Desingularization.PerfectBaseField k] (m s : ℕ) : Prop :=
  ∀ B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k, (B.effectiveDim < A.effectiveDim ∨ (B.effectiveDim = A.effectiveDim ∧ B.rank + s < A.rank ∧ B.CodimLE m)) → B.ExistsIdealSeeingOnRegion
end LocalizedFrame

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
end

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ) : Prop where
  pos : ∀ a, 0 < N a
  indep : AlgebraicIndependent i.fieldRange v
  gen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤
  X_eq : B.F.X = cubeExtensionSpace i A.F.X A.F.π v N
  π_eq : ∀ R' ∈ B.F.X, B.F.π R' = pullAlong i A.F.X A.F.π R'
  wt : ∃ σ : Fin B.j ≃ Fin A.j ⊕ ι, ∀ l (e : ι → ℤ) f, f ∈ A.F.G.pc l →
    i f * ∏ a, v a ^ e a ∈ B.F.G.pc (fun b => Sum.elim l e (σ b))
  lifts : LiftsChain i v A.c.M B.c.M

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X)
    (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  st : c.IsStable F.X J
  op : Desingularization.LogRegularModels.IsOpenSubspace F'.X (Desingularization.LogRegularModels.normalizedBlowup F.X J)
  G_eq : F'.G = F.G
  π_eq : ∀ R ∈ F'.X, F'.π R = Desingularization.LogRegularModels.pullback F.X F.π R
  lifts : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily F'.X) => ∀ R ∈ F'.X, m'.presentationsAt R = m.presentationsAt R) c.M c'.M

open Desingularization.Patching (Variable)
structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem (k : Type u) [Field k] where
  A : Finset Desingularization.Patching.Variable → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k
  i : ∀ {S T : Finset Desingularization.Patching.Variable}, S ⊆ T → ((A S).K →ₐ[k] (A T).K)
  i_refl : ∀ {S : Finset Desingularization.Patching.Variable} (h : S ⊆ S) f, i h f = f
  i_i : ∀ {R S T : Finset Desingularization.Patching.Variable} (h : R ⊆ S) (h' : S ⊆ T) f, i h' (i h f) = i (h.trans h') f
  μ : ∀ {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable), v ∈ S → (A S).K
  i_μ : ∀ {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) v (hv : v ∈ S), i h (μ v hv) = μ v (h hv)
  cube : ∀ {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube (A S) (A T) (i h)
    (fun a : ↥(T \ S) => μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun a => varExponent a.1)
end Desingularization.SemistableReduction.Cubes
