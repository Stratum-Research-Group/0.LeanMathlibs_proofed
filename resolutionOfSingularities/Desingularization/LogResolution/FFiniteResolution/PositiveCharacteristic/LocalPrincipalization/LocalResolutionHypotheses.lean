import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ModelGluingConditions
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
def TaylorGaussNormLe (π : IdealSheaf k K) (w : SeminormPoint k K) (R : Subalgebra k K) (A : Set K) (t : ℝ) : Prop :=
  HasTaylorFamily π R fun _ τ => ∀ f ∈ A, gaussNorm w (τ f) ≤ t
def IsTaylorCoeffIdeal (π : IdealSheaf k K) (R : Subalgebra k K) (A B : Set K) : Prop := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal π (fun _ => A) (fun _ => B) R
def addIdeal (I J : IdealSheaf k K) : IdealSheaf k K := fun R => spanIn R (I R ∪ J R)
end
variable (k : Type u) [Field k]
def NormalizedBlowupIntegrallyClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : BirationalSpace k K) J, ∀ S ∈ normalizedBlowup W J,
  ∀ x : K, IsIntegral S x → x ∈ S
def OpenSubsetIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (V W : BirationalSpace k K),
  IsNormalSeparatedVariety W → IsOpenIn V W → V.Nonempty → IsNormalSeparatedVariety V
def GradedChartsInter : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : TorusGrading k K j) (V V' : BirationalSpace k K),
  G.IsCoveredByGradedCharts V → G.IsCoveredByGradedCharts V' → G.IsCoveredByGradedCharts (V ∩ V')
def SpaceIsNormalizedBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j), F.IsNormalizedBlowup F.X
def LogBlowupPreservesLogRegular : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) I I' R S,
  F.IsAdmissibleIdeal F.X I → F.IsAdmissibleIdeal F.X I' → R ∈ normalizedBlowup F.X I → S ∈ normalizedBlowup F.X I' → Dominates S R → IsLogRegular (pullback F.X F.π) R →
  (∃ T ⊆ monomials (pullback F.X F.π) R, pullback F.X I' R = spanIn R T) →
  IsLogRegular (pullback F.X F.π) S ∧
  (∀ A B : Set K, A ⊆ R → IsTaylorCoeffIdeal (pullback F.X F.π) R A B → IsTaylorCoeffIdeal (pullback F.X F.π) S (spanIn S A) (spanIn S B)) ∧
  ∀ w ∈ F.tube F.X, w.HasCenterOn S → ∀ A : Set K, A ⊆ R → ∀ t : ℝ, 0 ≤ t →
    (TaylorGaussNormLe (pullback F.X F.π) w R A t ↔ TaylorGaussNormLe (pullback F.X F.π) w S (spanIn S A) t)
def MonomialIdealSeen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W R (T : Set K),
  F.IsNormalizedBlowup W → R ∈ W → IsLogRegular (pullback F.X F.π) R → T ⊆ monomials (pullback F.X F.π) R →
  (∀ B, IsTaylorCoeffIdeal (pullback F.X F.π) R (spanIn R T) B → B = spanIn R T) ∧
  ∀ w ∈ F.tube F.X, w.HasCenterOn R → ∀ t : ℝ, 0 ≤ t → (∀ f ∈ T, w.v f ≤ t) → TaylorGaussNormLe (pullback F.X F.π) w R (spanIn R T) t
def TaylorCoeffValueLe : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W R (A B : Set K),
  F.IsNormalizedBlowup W → R ∈ W → A ⊆ R → IsTaylorCoeffIdeal (pullback F.X F.π) R A B → ∀ w ∈ F.tube F.X, w.HasCenterOn R → ∀ t : ℝ, 0 ≤ t →
  TaylorGaussNormLe (pullback F.X F.π) w R A t → ∀ g ∈ B, w.v g ≤ t
def MonomialIdealStrictlyStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W (c : PresentationChain F W) V J,
  BoundaryIdealPrincipal F → F.IsNormalizedBlowup W → IsOpenIn V W → (∀ R ∈ V, IsMonomialIdeal (pullback F.X F.π) J R) → ∀ m ∈ c.M, m.StrictlyStabilizesIdeal V J
def StableNormalizedBlowupComp : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) (c : PresentationChain F F.X) J
  (c' : PresentationChain F (normalizedBlowup F.X J)) J', c.IsStableIdeal F.X J →
  List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily (normalizedBlowup F.X J)) => ∀ R ∈ normalizedBlowup F.X J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M →
  c'.IsStableIdeal (normalizedBlowup F.X J) J' → ∃ (J'' : IdealSheaf k K) (d : ℕ), c.IsStableIdeal F.X J'' ∧ normalizedBlowup F.X J'' = normalizedBlowup (normalizedBlowup F.X J) J' ∧
    ∀ R ∈ normalizedBlowup F.X J, pullback F.X J'' R = mulIdeal (powIdeal (pullback F.X J) d) J' R
def StableUnderIdealOps : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) (c : PresentationChain F F.X),
  c.IsStableIdeal F.X F.π ∧ ∀ I J, c.IsStableIdeal F.X I → c.IsStableIdeal F.X J →
    c.IsStableIdeal F.X (addIdeal I J) ∧ c.IsStableIdeal F.X (mulIdeal I J) ∧ ∀ n, c.IsStableIdeal F.X (powIdeal I n)
def BoundaryPowSubsetIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) J,
  F.IsAdmissibleIdeal F.X J → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ F.X, powIdeal F.π M R ⊆ J R
def IdealHasPosValue : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) J,
  F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X, ∀ R ∈ F.X, w.HasCenterOn R → ∃ f ∈ J R, 0 < w.v f
def PullbackIsAdmissible : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V J,
  F.IsNormalizedBlowup W → IsOpenIn V W → F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal V (pullback F.X J)
structure LocalResolutionHypotheses : Prop where
  nv : NormalizedBlowupIsVariety k
  cu : CloseUpExtendsIdeal k
  go : GoodLocusIsOpen k
  mm : TaylorCoeffIdealMonomial k
  sb : StableIdealClosureProperties k
  cl : ChainLiftsToBlowup k
  nn : NormalizedBlowupIntegrallyClosed k
  ov : OpenSubsetIsVariety k
  ii : GradedChartsInter k
  sm : SpaceIsNormalizedBlowup k
  ll : LogBlowupPreservesLogRegular k
  ms : MonomialIdealSeen k
  see : TaylorCoeffValueLe k
  mst : MonomialIdealStrictlyStable k
  bb : StableNormalizedBlowupComp k
  so : StableUnderIdealOps k
  pp : BoundaryPowSubsetIdeal k
  np : IdealHasPosValue k
  pq : PullbackIsAdmissible k
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
