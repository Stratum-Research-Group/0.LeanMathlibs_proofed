import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.BallPresentationsAndTorsors
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.PointwiseTower
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

structure LocalizedFrame (k : Type u) [Field k] where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra k K]
  j : ℕ
  F : TorusVarietyWithBoundary k K j
  c : PresentationChain F F.X
  pp : BoundaryIdealPrincipal F
attribute [instance] LocalizedFrame.instField LocalizedFrame.instAlgebra

variable {k : Type u} [Field k]
namespace LocalizedFrame
variable (A : LocalizedFrame k)
abbrev space : BirationalSpace k A.K := A.F.X
abbrev Point : Type u := GlobalPresentations.SeminormPoint k A.K
abbrev boundaryIdeal : IdealSheaf k A.K := pullback A.F.X A.F.π
abbrev IsStable (J : IdealSheaf k A.K) : Prop := A.c.IsStableIdeal A.F.X J
noncomputable abbrev idealNorm (J : IdealSheaf k A.K) (w : A.Point) : ℝ := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm A.F.X J w
noncomputable def effectiveDim : ℕ := A.F.G.effectiveDimension.toNat
noncomputable def rank : ℕ := A.F.G.rank
def HasCodimLE (m : ℕ) : Prop := ∀ w ∈ A.F.tube A.F.X, A.c.HasCodimLE A.F.X w m
def HasRelativeResolution [Desingularization.LogResolution.FFiniteCharPos k] : Prop := CubeVariables.ResolutionPredicates.ExtendsModelFromRegion A.F A.c
def levelSet (w : A.Point) : Set A.Point := {w' ∈ A.F.normalizedTube | ∀ J, A.IsStable J → A.idealNorm J w' = A.idealNorm J w}
def ResolvedInLowerCodim [Desingularization.LogResolution.FFiniteCharPos k] (m : ℕ) : Prop := ∀ (B : LocalizedFrame k) (m' : ℕ), B.effectiveDim = A.effectiveDim → m' + 1 = m → B.HasCodimLE m' → B.HasRelativeResolution
def ResolvedForSmaller [Desingularization.LogResolution.FFiniteCharPos k] (m s : ℕ) : Prop :=
  ∀ B : LocalizedFrame k, (B.effectiveDim < A.effectiveDim ∨ (B.effectiveDim = A.effectiveDim ∧ B.rank + s + 1 < A.rank ∧ B.HasCodimLE m)) → B.HasRelativeResolution
end LocalizedFrame

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
def InducesFixingVariables (i : K →ₐ[k] K') (v : ι → K') (p : LocalPresentation k K) (p' : LocalPresentation k K') : Prop :=
  InducesPresentation ⊤ (i.comp (Subalgebra.val ⊤)) p p' ∧ ∀ a, p'.τ (v a) = C (v a)
def LiftsFamilies (i : K →ₐ[k] K') (v : ι → K') {V : BirationalSpace k K} {V' : BirationalSpace k K'}
    (M : List (PresentationFamily V)) (M' : List (PresentationFamily V')) : Prop :=
  List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R' ∈ V',
    (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap i), InducesFixingVariables i v p p') ∧
    (∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', InducesFixingVariables i v p p')) M M'
def monomialCube (i : K →ₐ[k] K') (V : BirationalSpace k K) (π : IdealSheaf k K) (v : ι → K') (N : ι → ℕ) : BirationalSpace k K' :=
  {R' | ∃ R ∈ V, Dominates R' (R.map i) ∧ R' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k
    ((R.map i : Set K') ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) R)))}
def IsRestriction (i : K →ₐ[k] K') (w' : GlobalPresentations.SeminormPoint k K') (w : GlobalPresentations.SeminormPoint k K) : Prop :=
  w.R = w'.R.comap i ∧ ∀ f, w.v f = w'.v (i f)
def principalIdeal (f : K) : IdealSheaf k K := fun R => spanIn R {f}
end

structure IsCube (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ) : Prop where
  pos : ∀ a, 0 < N a
  indep : AlgebraicIndependent i.fieldRange v
  gen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤
  X_eq : B.F.X = monomialCube i A.F.X A.F.π v N
  π_eq : ∀ R' ∈ B.F.X, B.F.π R' = pullbackIdeal i A.F.X A.F.π R'
  wt : ∃ σ : Fin B.j ≃ Fin A.j ⊕ ι, ∀ l (e : ι → ℤ) f, f ∈ A.F.G.pc l →
    i f * ∏ a, v a ^ e a ∈ B.F.G.pc (fun b => Sum.elim l e (σ b))
  lifts : LiftsFamilies i v A.c.M B.c.M

structure IsLocalization {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F F' : TorusVarietyWithBoundary k K j) (c : PresentationChain F F.X)
    (c' : PresentationChain F' F'.X) (J : IdealSheaf k K) : Prop where
  st : c.IsStableIdeal F.X J
  op : IsOpenIn F'.X (normalizedBlowup F.X J)
  G_eq : F'.G = F.G
  π_eq : ∀ R ∈ F'.X, F'.π R = pullback F.X F.π R
  lifts : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily F'.X) => ∀ R ∈ F'.X, m'.presentationsAt R = m.presentationsAt R) c.M c'.M

open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
def variableExponent : Variable → ℕ
  | .inl _ => 1
  | .inr p => p.2 + 1
structure CubeSystem (k : Type u) [Field k] where
  A : Finset Variable → LocalizedFrame k
  i : ∀ {S T : Finset Variable}, S ⊆ T → ((A S).K →ₐ[k] (A T).K)
  i_refl : ∀ {S : Finset Variable} (h : S ⊆ S) f, i h f = f
  i_i : ∀ {R S T : Finset Variable} (h : R ⊆ S) (h' : S ⊆ T) f, i h' (i h f) = i (h.trans h') f
  μ : ∀ {S : Finset Variable} (v : Variable), v ∈ S → (A S).K
  i_μ : ∀ {S T : Finset Variable} (h : S ⊆ T) v (hv : v ∈ S), i h (μ v hv) = μ v (h hv)
  cube : ∀ {S T : Finset Variable} (h : S ⊆ T), IsCube (A S) (A T) (i h)
    (fun a : ↥(T \ S) => μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun a => variableExponent a.1)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
