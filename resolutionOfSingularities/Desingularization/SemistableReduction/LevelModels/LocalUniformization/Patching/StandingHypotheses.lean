import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SemistableBlowupOverStrata
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
def TaylorBoundedBy (π : IdealSheaf vk K) (w : SeminormPoint vk K) (R : Subalgebra vk.integer K) (A : Set K) (t : ℝ) : Prop :=
  HasLogTaylorExpansion π R fun _ τ => ∀ f ∈ A, gaussNorm w (τ f) ≤ t
def IsLogDerivativeClosureOfSets (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (A B : Set K) : Prop := IsLogDerivativeClosure π (fun _ => A) (fun _ => B) R
def idealAdd (I J : IdealSheaf vk K) : IdealSheaf vk K := fun R => span R (I R ∪ J R)
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def NormalizedBlowupIsIntegrallyClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : ModelSpace vk K) J, ∀ S ∈ normalizedBlowup W J,
  ∀ x : K, IsIntegral S x → x ∈ S
def OpenSubspaceIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (V W : ModelSpace vk K),
  IsSeparatedVariety W → IsOpenSubspace V W → V.Nonempty → IsSeparatedVariety V
def InterIsCoveredByHomogeneousCharts : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : TorusGrading vk K j) (V V' : ModelSpace vk K),
  G.IsCoveredByHomogeneousCharts V → G.IsCoveredByHomogeneousCharts V' → G.IsCoveredByHomogeneousCharts (V ∩ V')
def VarietyIsAdmissibleBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j), F.IsAdmissibleBlowup F.X
def LogBlowupPreservesLocalStructure : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) I I' R S,
  F.IsAdmissibleIdeal F.X I → F.IsAdmissibleIdeal F.X I' → R ∈ normalizedBlowup F.X I → S ∈ normalizedBlowup F.X I' → Dominates S R → HasLogCoordinates (pullback F.X F.π) R →
  (∃ T ⊆ monomials (pullback F.X F.π) R, pullback F.X I' R = span R T) →
  HasLogCoordinates (pullback F.X F.π) S ∧
  (∀ A B : Set K, A ⊆ R → IsLogDerivativeClosureOfSets (pullback F.X F.π) R A B → IsLogDerivativeClosureOfSets (pullback F.X F.π) S (span S A) (span S B)) ∧
  ∀ w ∈ F.tube F.X, w.HasCenter S → ∀ A : Set K, A ⊆ R → ∀ t : ℝ, 0 ≤ t →
    (TaylorBoundedBy (pullback F.X F.π) w R A t ↔ TaylorBoundedBy (pullback F.X F.π) w S (span S A) t)
def MonomialIdealTaylorBounded : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W R (T : Set K),
  F.IsAdmissibleBlowup W → R ∈ W → HasLogCoordinates (pullback F.X F.π) R → T ⊆ monomials (pullback F.X F.π) R →
  (∀ B, IsLogDerivativeClosureOfSets (pullback F.X F.π) R (span R T) B → B = span R T) ∧
  ∀ w ∈ F.tube F.X, w.HasCenter R → ∀ t : ℝ, 0 ≤ t → (∀ f ∈ T, w.v f ≤ t) → TaylorBoundedBy (pullback F.X F.π) w R (span R T) t
def LogDerivativeClosureBoundedOfTaylorBounded : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W R (A B : Set K),
  F.IsAdmissibleBlowup W → R ∈ W → A ⊆ R → IsLogDerivativeClosureOfSets (pullback F.X F.π) R A B → ∀ w ∈ F.tube F.X, w.HasCenter R → ∀ t : ℝ, 0 ≤ t →
  TaylorBoundedBy (pullback F.X F.π) w R A t → ∀ g ∈ B, w.v g ≤ t
def MonomialIdealStrictlyStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W (c : PresentationChain F W) V J,
  BoundaryIdealIsPrincipal F → F.IsAdmissibleBlowup W → IsOpenSubspace V W → (∀ R ∈ V, IsMonomialIdeal (pullback F.X F.π) J R) → ∀ m ∈ c.M, m.StrictlyStabilizesIdeal V J
def BlowupOfBlowupIsStableBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) (c : PresentationChain F F.X) J
  (c' : PresentationChain F (normalizedBlowup F.X J)) J', c.IsStableIdeal F.X J →
  List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily (normalizedBlowup F.X J)) => ∀ R ∈ normalizedBlowup F.X J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M →
  c'.IsStableIdeal (normalizedBlowup F.X J) J' → ∃ (J'' : IdealSheaf vk K) (d : ℕ), c.IsStableIdeal F.X J'' ∧ normalizedBlowup F.X J'' = normalizedBlowup (normalizedBlowup F.X J) J' ∧
    ∀ R ∈ normalizedBlowup F.X J, pullback F.X J'' R = idealMul (idealPow (pullback F.X J) d) J' R
def StableUnderIdealOperations : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) (c : PresentationChain F F.X),
  c.IsStableIdeal F.X F.π ∧ ∀ I J, c.IsStableIdeal F.X I → c.IsStableIdeal F.X J →
    c.IsStableIdeal F.X (idealAdd I J) ∧ c.IsStableIdeal F.X (idealMul I J) ∧ ∀ n, c.IsStableIdeal F.X (idealPow I n)
def BoundaryIdealPowLE : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) J,
  F.IsAdmissibleIdeal F.X J → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ F.X, idealPow F.π M R ⊆ J R
def ExistsPosValueOfAdmissibleIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) J,
  F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X, ∀ R ∈ F.X, w.HasCenter R → ∃ f ∈ J R, 0 < w.v f
def PullbackIsAdmissibleIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V J,
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal V (pullback F.X J)
structure StandingHypotheses : Prop where
  nv : BlowupOfVarietyIsVariety vk
  cu : ClosureExtendsIdeal vk
  go : GoodLocusIsOpen vk
  mm : LogDerivativeClosureMonomial vk
  sb : StableIdealBasicProperties vk
  cl : ChainLiftsToBlowupOfStableIdeal vk
  nn : NormalizedBlowupIsIntegrallyClosed vk
  ov : OpenSubspaceIsVariety vk
  ii : InterIsCoveredByHomogeneousCharts vk
  sm : VarietyIsAdmissibleBlowup vk
  ll : LogBlowupPreservesLocalStructure vk
  ms : MonomialIdealTaylorBounded vk
  see : LogDerivativeClosureBoundedOfTaylorBounded vk
  mst : MonomialIdealStrictlyStable vk
  bb : BlowupOfBlowupIsStableBlowup vk
  so : StableUnderIdealOperations vk
  pp : BoundaryIdealPowLE vk
  np : ExistsPosValueOfAdmissibleIdeal vk
  pq : PullbackIsAdmissibleIdeal vk
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
