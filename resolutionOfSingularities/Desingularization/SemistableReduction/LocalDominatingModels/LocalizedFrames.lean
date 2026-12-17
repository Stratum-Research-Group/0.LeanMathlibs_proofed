import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.Torification
import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
import Desingularization.CubePatching.PointwiseModelSystem
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

structure LocalizedFrame (k : Type u) [Field k] where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra k K]
  j : ℕ
  F : Desingularization.LogRegularModels.TorusInvariantPair k K j
  c : PresentationChain F F.X
  pp : IsPrincipalUniformizer F
attribute [instance] LocalizedFrame.instField LocalizedFrame.instAlgebra

variable {k : Type u} [Field k]
namespace LocalizedFrame
variable (A : LocalizedFrame k)
abbrev space : Desingularization.LogRegularModels.Model k A.K := A.F.X
abbrev Point : Type u := Desingularization.LogRegularModels.SeminormPoint k A.K
abbrev uniformizerIdeal : Desingularization.LogRegularModels.IdealSheaf k A.K := Desingularization.LogRegularModels.pullback A.F.X A.F.π
abbrev IsStable (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop := A.c.IsStable A.F.X J
noncomputable abbrev idealNorm (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) : ℝ := Desingularization.LogRegularModels.idealNorm A.F.X J w
noncomputable def effectiveDim : ℕ := A.F.G.effectiveDim.toNat
noncomputable def rank : ℕ := A.F.G.torusRank
def CodimLE (m : ℕ) : Prop := ∀ w ∈ A.F.tube A.F.X, A.c.CodimLE A.F.X w m
def ExistsIdealSeeingOnRegion [Desingularization.PerfectBaseField k] : Prop := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.ExistsIdealSeeingOnRegion A.F A.c
def levelSet (w : A.Point) : Set A.Point := {w' ∈ A.F.link | ∀ J, A.IsStable J → A.idealNorm J w' = A.idealNorm J w}
def ExistsIdealSeeingOfLowerCodim [Desingularization.PerfectBaseField k] (m : ℕ) : Prop := ∀ (B : LocalizedFrame k) (m' : ℕ), B.effectiveDim = A.effectiveDim → m' + 1 = m → B.CodimLE m' → B.ExistsIdealSeeingOnRegion
def ExistsIdealSeeingOfSmaller [Desingularization.PerfectBaseField k] (m s : ℕ) : Prop :=
  ∀ B : LocalizedFrame k, (B.effectiveDim < A.effectiveDim ∨ (B.effectiveDim = A.effectiveDim ∧ B.rank + s < A.rank ∧ B.CodimLE m)) → B.ExistsIdealSeeingOnRegion
end LocalizedFrame

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
def InducesFixing (i : K →ₐ[k] K') (v : ι → K') (p : LocalPresentation k K) (p' : LocalPresentation k K') : Prop :=
  Induces ⊤ (i.comp (Subalgebra.val ⊤)) p p' ∧ ∀ a, p'.τ (v a) = C (v a)
def LiftsChain (i : K →ₐ[k] K') (v : ι → K') {V : Desingularization.LogRegularModels.Model k K} {V' : Desingularization.LogRegularModels.Model k K'}
    (M : List (PresentationFamily V)) (M' : List (PresentationFamily V')) : Prop :=
  List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R' ∈ V',
    (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap i), InducesFixing i v p p') ∧
    (∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', InducesFixing i v p p')) M M'
def cubeExtensionSpace (i : K →ₐ[k] K') (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (v : ι → K') (N : ι → ℕ) : Desingularization.LogRegularModels.Model k K' :=
  {R' | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k
    ((R.map i : Set K') ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) R)))}
def IsRestriction (i : K →ₐ[k] K') (w' : Desingularization.LogRegularModels.SeminormPoint k K') (w : Desingularization.LogRegularModels.SeminormPoint k K) : Prop :=
  w.R = w'.R.comap i ∧ ∀ f, w.v f = w'.v (i f)
def principalIdeal (f : K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R {f}
end

structure IsCube (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ) : Prop where
  pos : ∀ a, 0 < N a
  indep : AlgebraicIndependent i.fieldRange v
  gen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤
  X_eq : B.F.X = cubeExtensionSpace i A.F.X A.F.π v N
  π_eq : ∀ R' ∈ B.F.X, B.F.π R' = pullAlong i A.F.X A.F.π R'
  wt : ∃ σ : Fin B.j ≃ Fin A.j ⊕ ι, ∀ l (e : ι → ℤ) f, f ∈ A.F.G.pc l →
    i f * ∏ a, v a ^ e a ∈ B.F.G.pc (fun b => Sum.elim l e (σ b))
  lifts : LiftsChain i v A.c.M B.c.M

structure IsFrameLocalization {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : PresentationChain F F.X)
    (c' : PresentationChain F' F'.X) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  st : c.IsStable F.X J
  op : Desingularization.LogRegularModels.IsOpenSubspace F'.X (Desingularization.LogRegularModels.normalizedBlowup F.X J)
  G_eq : F'.G = F.G
  π_eq : ∀ R ∈ F'.X, F'.π R = Desingularization.LogRegularModels.pullback F.X F.π R
  lifts : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily F'.X) => ∀ R ∈ F'.X, m'.presentationsAt R = m.presentationsAt R) c.M c'.M

open Desingularization.Patching (Variable)
def varExponent : Desingularization.Patching.Variable → ℕ
  | .inl _ => 1
  | .inr p => p.2 + 1
structure CubeSystem (k : Type u) [Field k] where
  A : Finset Desingularization.Patching.Variable → LocalizedFrame k
  i : ∀ {S T : Finset Desingularization.Patching.Variable}, S ⊆ T → ((A S).K →ₐ[k] (A T).K)
  i_refl : ∀ {S : Finset Desingularization.Patching.Variable} (h : S ⊆ S) f, i h f = f
  i_i : ∀ {R S T : Finset Desingularization.Patching.Variable} (h : R ⊆ S) (h' : S ⊆ T) f, i h' (i h f) = i (h.trans h') f
  μ : ∀ {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable), v ∈ S → (A S).K
  i_μ : ∀ {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) v (hv : v ∈ S), i h (μ v hv) = μ v (h hv)
  cube : ∀ {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T), IsCube (A S) (A T) (i h)
    (fun a : ↥(T \ S) => μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun a => varExponent a.1)
end Desingularization.SemistableReduction.Cubes
