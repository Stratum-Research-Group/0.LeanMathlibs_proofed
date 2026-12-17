import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
import Desingularization.LogResolution.LocalPrincipalization.StandingHypotheses
import Desingularization.CubePatching.PointwiseModelSystem
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FrameTowers
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions
universe u

structure LocalizedFrame (k : Type u) [Field k] where
  K : Type u
  [instFieldFunctionField : Field K]
  [instAlgebraFunctionField : Algebra k K]
  j : ℕ
  F : Desingularization.LogRegularModels.TorusInvariantPair k K j
  c : PresentationChain F F.X
  pp : IsUniformizerPrincipal F
attribute [instance] LocalizedFrame.instFieldFunctionField LocalizedFrame.instAlgebraFunctionField

variable {k : Type u} [Field k]
namespace LocalizedFrame
variable (A : LocalizedFrame k)
abbrev space : Desingularization.LogRegularModels.Model k A.K := A.F.X
abbrev Point : Type u := Desingularization.LogRegularModels.SeminormPoint k A.K
abbrev uniformizerIdeal : Desingularization.LogRegularModels.IdealSheaf k A.K := Desingularization.LogRegularModels.pullback A.F.X A.F.π
abbrev IsStableIdeal (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop := A.c.IsStable A.F.X J
noncomputable abbrev idealNorm (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) : ℝ := Desingularization.LogRegularModels.idealNorm A.F.X J w
end LocalizedFrame

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
def ExtendsPresentation (i : K →ₐ[k] K') (v : ι → K') (p : Presentation k K) (p' : Presentation k K') : Prop :=
  Induces ⊤ (i.comp (Subalgebra.val ⊤)) p p' ∧ ∀ a, p'.τ (v a) = C (v a)
def LiftsFamilies (i : K →ₐ[k] K') (v : ι → K') {V : Desingularization.LogRegularModels.Model k K} {V' : Desingularization.LogRegularModels.Model k K'}
    (M : List (PresentationFamily V)) (M' : List (PresentationFamily V')) : Prop :=
  List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R' ∈ V',
    (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap i), ExtendsPresentation i v p p') ∧
    (∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', ExtendsPresentation i v p p')) M M'
def monomialCube (i : K →ₐ[k] K') (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (v : ι → K') (N : ι → ℕ) : Desingularization.LogRegularModels.Model k K' :=
  {R' | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k
    ((R.map i : Set K') ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' idealPow π (N a) R)))}
def principalIdeal (f : K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R {f}
end

structure IsCube (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ) : Prop where
  pos : ∀ a, 0 < N a
  indep : AlgebraicIndependent i.fieldRange v
  gen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤
  X_eq : B.F.X = monomialCube i A.F.X A.F.π v N
  π_eq : ∀ R' ∈ B.F.X, B.F.π R' = pullAlong i A.F.X A.F.π R'
  wt : ∃ σ : Fin B.j ≃ Fin A.j ⊕ ι, ∀ l (e : ι → ℤ) f, f ∈ A.F.G.pc l →
    i f * ∏ a, v a ^ e a ∈ B.F.G.pc (fun b => Sum.elim l e (σ b))
  lifts : LiftsFamilies i v A.c.M B.c.M

open Desingularization.Patching (Variable)
def coordExponent : Desingularization.Patching.Variable → ℕ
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
    (fun a : ↥(T \ S) => μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun a => coordExponent a.1)
end Desingularization.LogResolution.FrameTowers
