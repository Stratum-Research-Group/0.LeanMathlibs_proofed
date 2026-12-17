import Mathlib
import Foliation.Statement.EquivariantResolutionHypothesis
import ResolutionCharZero.Blowup.SeqRel
import ResolutionCharZero.Principalization.DimRecursion
import ResolutionCharZero.Principalization.KollarAlgorithm
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Resolution.KollarPrincipalization
import ResolutionCharZero.Descent.AffineRule

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

def LiftsAlongBlowupSeq {k : Type u} [Field k] {X : Scheme.{u}} (s : BlowupSeq X) (p : X ⟶ Spec (CommRingCat.of k))
    (θ : SchemeDerivation k X p) : Prop :=
  ∃ θs : ∀ i : ℕ, SchemeDerivation k (s.obj i) (s.structMap i ≫ p),
    (θs 0).IsLift s.isoZero.hom θ ∧
    ∀ i, i < s.length → (θs i).Preserves (s.center i) ∧ (θs (i + 1)).IsLift (s.blowupMap i) (θs i)

def DerivationsLiftAlongMarkedSeq (T : MarkedTriple.{u}) (s : T.Seq) : Prop :=
  ∀ θ : SchemeDerivation T.base T.scheme T.structMap,
    θ.Preserves T.ideal → (∀ D ∈ T.boundary, θ.Preserves D) →
      LiftsAlongBlowupSeq s.toBlowupSeq T.structMap θ

def MaxOrderReductionLiftsDerivations (P : ℕ → Prop) (L : Principalization.{u}) : Prop :=
  ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → DerivationsLiftAlongMarkedSeq T (L T)

def OrderReductionLiftsDerivations (P : ℕ → Prop) (L : Principalization.{u}) : Prop :=
  ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded → DerivationsLiftAlongMarkedSeq T (L T)

def DivisorReductionLiftsDerivations (P : ℕ → Prop) (j : ℕ) (L : Principalization.{u}) : Prop :=
  ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim → T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → j < T.boundary.length → DerivationsLiftAlongMarkedSeq T (L T)

def LiftsPreserveMarkedIdealAndBoundary : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (s : MarkedBlowupSeq p I m E) (θ : SchemeDerivation k X p)
    (θs : ∀ i : ℕ, SchemeDerivation k (s.toBlowupSeq.obj i) (s.toBlowupSeq.structMap i ≫ p)),
    θ.Preserves I → (∀ D ∈ E, θ.Preserves D) →
    (θs 0).IsLift s.toBlowupSeq.isoZero.hom θ →
    (∀ i, i < s.toBlowupSeq.length → (θs i).Preserves (s.toBlowupSeq.center i) ∧
      (θs (i + 1)).IsLift (s.toBlowupSeq.blowupMap i) (θs i)) →
    ∀ i, i ≤ s.toBlowupSeq.length → (θs i).Preserves (s.ideal i) ∧ ∀ D ∈ s.boundary i, (θs i).Preserves D

def LiftsAlongStrictPullbackSeqIff : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (h : X' ⟶ X),
    Function.Surjective h.base → (∀ x : X', ∃ V : X'.Opens, x ∈ V ∧ IsOpenImmersion (V.ι ≫ h)) →
    ∀ (s : BlowupSeq X) (s' : BlowupSeq X'), IsStrictPullbackSeq h s' s →
    ∀ (θ : SchemeDerivation k X p) (θ' : SchemeDerivation k X' (h ≫ p)), θ'.IsLift h θ →
      (LiftsAlongBlowupSeq s p θ ↔ LiftsAlongBlowupSeq s' (h ≫ p) θ')

def DivisorReductionLiftsOfLowerMaxOrder : Prop :=
  ∀ (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ),
    MaxOrderReductionLiftsDerivations (fun d => d < n) ((kollarRules hres).stageIn n).maxOrderRed →
    ∀ j : ℕ, DivisorReductionLiftsDerivations (fun d => d ≤ n) j ((kollarRules hres).stageDivisor n j)

def OrderReductionLiftsOfDivisorReduction : Prop :=
  ∀ (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ),
    (∀ j : ℕ, DivisorReductionLiftsDerivations (fun d => d ≤ n) j ((kollarRules hres).stageDivisor n j)) →
    OrderReductionLiftsDerivations (fun d => d ≤ n) ((kollarRules hres).stageOut n).orderRed

def MaxOrderReductionLiftsOfOrderReduction : Prop :=
  ∀ (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ),
    OrderReductionLiftsDerivations (fun d => d ≤ n) ((kollarRules hres).stageOut n).orderRed →
    MaxOrderReductionLiftsDerivations (fun d => d ≤ n) ((kollarRules hres).stageOut n).maxOrderRed

def MaxOrderReductionLiftsEveryStage : Prop :=
  ∀ (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ),
    MaxOrderReductionLiftsDerivations (fun d => d ≤ n) ((kollarRules hres).stageOut n).maxOrderRed

def AffineRuleLiftsDerivations : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [AlgebraicGeometry.IsReduced Y] [IsAffine Y] (θ : SchemeDerivation k Y p),
    LiftsAlongBlowupSeq (kollarAffineRule k Y p) p θ

def ExistsResolutionRuleFromAffineRule : Prop :=
  ∃ R : ResolutionRule.{u},
    IsResolutionRule R ∧ IsSmoothOfRelDimFunctorial R ∧ IsFieldFunctorial R ∧
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType p] [QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
      ComesFromRule kollarAffineRule k Y p (R k Y p)

end Foliation.EquivariantResolution
