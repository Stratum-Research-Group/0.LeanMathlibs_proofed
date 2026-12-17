import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.TorificationAndBallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.PointwiseModelSystem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

structure LocalizedFrame {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra k K]
  j : ℕ
  F : EquivariantVarietyWithBoundary vk K j
  c : PresentationChain F F.X
  pp : BoundaryIdealIsPrincipal F
attribute [instance] LocalizedFrame.instField LocalizedFrame.instAlgebra

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
namespace LocalizedFrame
variable (A : LocalizedFrame vk)
abbrev variety : ModelSpace vk A.K := A.F.X
abbrev Point : Type u := GlobalPrincipalization.SeminormPoint vk A.K
abbrev boundaryIdeal : IdealSheaf vk A.K := pullback A.F.X A.F.π
abbrev IsStableIdeal (J : IdealSheaf vk A.K) : Prop := A.c.IsStableIdeal A.F.X J
noncomputable abbrev idealNorm (J : IdealSheaf vk A.K) (w : A.Point) : ℝ := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm A.F.X J w
noncomputable def degreeZeroTrdeg : ℕ := A.F.G.degreeZeroTrdeg.toNat
noncomputable def rank : ℕ := A.F.G.rank
def CodimLE (m : ℕ) : Prop := ∀ w ∈ A.F.tube A.F.X, A.c.CodimLE A.F.X w m
def ExtendsEquivalenceOnSector [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : Prop := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ExtendsEquivalenceOnSector A.F A.c
def levelSet (w : A.Point) : Set A.Point := {w' ∈ A.F.normalizedTube | ∀ J, A.IsStableIdeal J → A.idealNorm J w' = A.idealNorm J w}
def ExtendsEquivalenceBelowCodim [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (m : ℕ) : Prop := ∀ (B : LocalizedFrame vk) (m' : ℕ), B.degreeZeroTrdeg = A.degreeZeroTrdeg → m' + 1 = m → B.CodimLE m' → B.ExtendsEquivalenceOnSector
def ExtendsEquivalenceOnSmallerFrames [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (m s : ℕ) : Prop :=
  ∀ B : LocalizedFrame vk, (B.degreeZeroTrdeg < A.degreeZeroTrdeg ∨ (B.degreeZeroTrdeg = A.degreeZeroTrdeg ∧ B.rank + s < A.rank ∧ B.CodimLE m)) → B.ExtendsEquivalenceOnSector
end LocalizedFrame

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
def ExtendsPresentationFixingVars (i : K →ₐ[k] K') (v : ι → K') (p : LocalPresentation vk K) (p' : LocalPresentation vk K') : Prop :=
  InducesPresentation ⊤ ((i.restrictScalars vk.integer).comp (Subalgebra.val ⊤)) p p' ∧ ∀ a, p'.τ (v a) = C (v a)
def LiftsFamilies (i : K →ₐ[k] K') (v : ι → K') {V : ModelSpace vk K} {V' : ModelSpace vk K'}
    (M : List (PresentationFamily V)) (M' : List (PresentationFamily V')) : Prop :=
  List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R' ∈ V',
    (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap (i.restrictScalars vk.integer)), ExtendsPresentationFixingVars i v p p') ∧
    (∀ p ∈ m.presentationsAt (R'.comap (i.restrictScalars vk.integer)), ∃ p' ∈ m'.presentationsAt R', ExtendsPresentationFixingVars i v p p')) M M'
def cubeModelSpace (i : K →ₐ[k] K') (V : ModelSpace vk K) (π : IdealSheaf vk K) (v : ι → K') (N : ι → ℕ) : ModelSpace vk K' :=
  {R' | ∃ R ∈ V, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer
    ((R.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' idealPow π (N a) R)))}
def IsRestriction (i : K →ₐ[k] K') (w' : GlobalPrincipalization.SeminormPoint vk K') (w : GlobalPrincipalization.SeminormPoint vk K) : Prop :=
  w.R = w'.R.comap (i.restrictScalars vk.integer) ∧ ∀ f, w.v f = w'.v (i f)
def principalIdeal (f : K) : IdealSheaf vk K := fun R => span R {f}
end

structure IsCube (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ) : Prop where
  pos : ∀ a, 0 < N a
  indep : AlgebraicIndependent i.fieldRange v
  gen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤
  X_eq : B.F.X = cubeModelSpace i A.F.X A.F.π v N
  π_eq : ∀ R' ∈ B.F.X, B.F.π R' = pullbackIdeal i A.F.X A.F.π R'
  wt : ∃ σ : Fin B.j ≃ Fin A.j ⊕ ι, ∀ l (e : ι → ℤ) f, f ∈ A.F.G.pc l →
    i f * ∏ a, v a ^ e a ∈ B.F.G.pc (fun b => Sum.elim l e (σ b))
  lifts : LiftsFamilies i v A.c.M B.c.M

structure IsLocalization {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F F' : EquivariantVarietyWithBoundary vk K j) (c : PresentationChain F F.X)
    (c' : PresentationChain F' F'.X) (J : IdealSheaf vk K) : Prop where
  st : c.IsStableIdeal F.X J
  op : IsOpenSubspace F'.X (normalizedBlowup F.X J)
  G_eq : F'.G = F.G
  π_eq : ∀ R ∈ F'.X, F'.π R = pullback F.X F.π R
  lifts : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily F'.X) => ∀ R ∈ F'.X, m'.presentationsAt R = m.presentationsAt R) c.M c'.M

open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
def variableBoundExponent : VariableIndex → ℕ
  | .inl _ => 1
  | .inr p => p.2 + 1
structure CubeSystem {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] where
  A : Finset VariableIndex → LocalizedFrame vk
  i : ∀ {S T : Finset VariableIndex}, S ⊆ T → ((A S).K →ₐ[k] (A T).K)
  i_refl : ∀ {S : Finset VariableIndex} (h : S ⊆ S) f, i h f = f
  i_i : ∀ {R S T : Finset VariableIndex} (h : R ⊆ S) (h' : S ⊆ T) f, i h' (i h f) = i (h.trans h') f
  μ : ∀ {S : Finset VariableIndex} (v : VariableIndex), v ∈ S → (A S).K
  i_μ : ∀ {S T : Finset VariableIndex} (h : S ⊆ T) v (hv : v ∈ S), i h (μ v hv) = μ v (h hv)
  cube : ∀ {S T : Finset VariableIndex} (h : S ⊆ T), IsCube (A S) (A T) (i h)
    (fun a : ↥(T \ S) => μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun a => variableBoundExponent a.1)
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
