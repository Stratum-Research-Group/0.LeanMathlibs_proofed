import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
def GaussNormTaylorCoeffLe (π : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K) (A : Set K) (t : ℝ) : Prop :=
  HasLogTaylorExpansion π R fun _ τ => ∀ f ∈ A, gaussNorm w (τ f) ≤ t
def IsTaylorCoeffIdealAt (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (A B : Set K) : Prop := IsTaylorCoeffIdeal π (fun _ => A) (fun _ => B) R
def addIdeal (I J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R (I R ∪ J R)
end
variable (k : Type u) [Field k]
def NormalizedBlowupIntegrallyClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : Desingularization.LogRegularModels.Model k K) J, ∀ S ∈ Desingularization.LogRegularModels.normalizedBlowup W J,
  ∀ x : K, IsIntegral S x → x ∈ S
def IsVarietyOfIsOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (V W : Desingularization.LogRegularModels.Model k K),
  Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsOpenSubspace V W → V.Nonempty → Desingularization.LogRegularModels.IsNormalVariety V
def InvSpaceInter : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : Desingularization.LogRegularModels.TorusGrading k K j) (V V' : Desingularization.LogRegularModels.Model k K),
  G.IsCoveredByInvariantCharts V → G.IsCoveredByInvariantCharts V' → G.IsCoveredByInvariantCharts (V ∩ V')
def IsModelSelf : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j), F.IsNormalizedBlowupModel F.X
def LogBlowupLocalProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) I I' R S,
  F.IsAdmissibleIdeal F.X I → F.IsAdmissibleIdeal F.X I' → R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I → S ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I' → Desingularization.LogRegularModels.Dominates S R → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R →
  (∃ T ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R, Desingularization.LogRegularModels.pullback F.X I' R = Desingularization.LogRegularModels.spanIn R T) →
  Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S ∧
  (∀ A B : Set K, A ⊆ R → IsTaylorCoeffIdealAt (Desingularization.LogRegularModels.pullback F.X F.π) R A B → IsTaylorCoeffIdealAt (Desingularization.LogRegularModels.pullback F.X F.π) S (Desingularization.LogRegularModels.spanIn S A) (Desingularization.LogRegularModels.spanIn S B)) ∧
  ∀ w ∈ F.tube F.X, w.HasCenter S → ∀ A : Set K, A ⊆ R → ∀ t : ℝ, 0 ≤ t →
    (GaussNormTaylorCoeffLe (Desingularization.LogRegularModels.pullback F.X F.π) w R A t ↔ GaussNormTaylorCoeffLe (Desingularization.LogRegularModels.pullback F.X F.π) w S (Desingularization.LogRegularModels.spanIn S A) t)
def MonomialIdealBoundsTaylor : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W R (T : Set K),
  F.IsNormalizedBlowupModel W → R ∈ W → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R → T ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R →
  (∀ B, IsTaylorCoeffIdealAt (Desingularization.LogRegularModels.pullback F.X F.π) R (Desingularization.LogRegularModels.spanIn R T) B → B = Desingularization.LogRegularModels.spanIn R T) ∧
  ∀ w ∈ F.tube F.X, w.HasCenter R → ∀ t : ℝ, 0 ≤ t → (∀ f ∈ T, w.v f ≤ t) → GaussNormTaylorCoeffLe (Desingularization.LogRegularModels.pullback F.X F.π) w R (Desingularization.LogRegularModels.spanIn R T) t
def ValuationLeOfGaussNormTaylorCoeffLe : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W R (A B : Set K),
  F.IsNormalizedBlowupModel W → R ∈ W → A ⊆ R → IsTaylorCoeffIdealAt (Desingularization.LogRegularModels.pullback F.X F.π) R A B → ∀ w ∈ F.tube F.X, w.HasCenter R → ∀ t : ℝ, 0 ≤ t →
  GaussNormTaylorCoeffLe (Desingularization.LogRegularModels.pullback F.X F.π) w R A t → ∀ g ∈ B, w.v g ≤ t
def MonomialIdealStrictlyStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W (c : PresentationChain F W) V J,
  IsPrincipalUniformizer F → F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) J R) → ∀ m ∈ c.M, m.IsStrictlyStable V J
def BlowupCompositionStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : PresentationChain F F.X) J
  (c' : PresentationChain F (Desingularization.LogRegularModels.normalizedBlowup F.X J)) J', c.IsStable F.X J →
  List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily (Desingularization.LogRegularModels.normalizedBlowup F.X J)) => ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M →
  c'.IsStable (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' → ∃ (J'' : Desingularization.LogRegularModels.IdealSheaf k K) (d : ℕ), c.IsStable F.X J'' ∧ Desingularization.LogRegularModels.normalizedBlowup F.X J'' = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' ∧
    ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, Desingularization.LogRegularModels.pullback F.X J'' R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback F.X J) d) J' R
def IsStableUnderIdealOps : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : PresentationChain F F.X),
  c.IsStable F.X F.π ∧ ∀ I J, c.IsStable F.X I → c.IsStable F.X J →
    c.IsStable F.X (addIdeal I J) ∧ c.IsStable F.X (mulIdeal I J) ∧ ∀ n, c.IsStable F.X (powIdeal I n)
def ExistsPowIdealLe : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) J,
  F.IsAdmissibleIdeal F.X J → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ F.X, powIdeal F.π M R ⊆ J R
def ExistsMemIdealValuationPos : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) J,
  F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X, ∀ R ∈ F.X, w.HasCenter R → ∃ f ∈ J R, 0 < w.v f
def PullbackIsQuasiCoherent : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V J,
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal V (Desingularization.LogRegularModels.pullback F.X J)
structure Hypotheses : Prop where
  nv : NormalizedBlowupIsVariety k
  cu : ClosureExtendsIdeal k
  go : GoodLocusIsOpen k
  mm : TaylorCoeffIdealMonomial k
  sb : StableIdealClosureProperties k
  cl : ChainLiftsToBlowup k
  nn : NormalizedBlowupIntegrallyClosed k
  ov : IsVarietyOfIsOpen k
  ii : InvSpaceInter k
  sm : IsModelSelf k
  ll : LogBlowupLocalProperties k
  ms : MonomialIdealBoundsTaylor k
  see : ValuationLeOfGaussNormTaylorCoeffLe k
  mst : MonomialIdealStrictlyStable k
  bb : BlowupCompositionStable k
  so : IsStableUnderIdealOps k
  pp : ExistsPowIdealLe k
  np : ExistsMemIdealValuationPos k
  pq : PullbackIsQuasiCoherent k
end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
