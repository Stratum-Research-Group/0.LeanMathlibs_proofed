import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.SequenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SequenceConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SingularLocusSubsetNonRegularLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X],
    ((_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.smoothLocusComplement f : TopologicalSpace.Closeds X) : Set X) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus X

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ResolutionCentersNowhereDense : Prop :=
  ∀ (R : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ResolutionRule.{u}), _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsStrongResolutionRule R →
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X],
    ∀ i < (R k X f).length, IsNowhereDense (((R k X f).center i).support : Set ((R k X f).schemeAt i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SmoothLocallyOfRelativeDimension : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X),
    ∃ (U : X.Opens) (n : ℕ), x ∈ U ∧ SmoothOfRelativeDimension n (U.ι ≫ f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsPullbackSeqTransitive : Prop :=
  ∀ {X X' X'' : Scheme.{u}} (φ : X' ⟶ X) (ψ : X'' ⟶ X') (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X)
    (s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X') (t : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X''),
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ s' s → _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence ψ t s' → _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (ψ ≫ φ) t s

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExistsPullbackSeqAlongFlat : Prop :=
  ∀ {X X' : Scheme.{u}} (φ : X' ⟶ X) [Flat φ] (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X),
    ∃ t : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X', _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ t s

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.BlowupSeqExtendsFromClosedOpen : Prop :=
  ∀ {G Q : Scheme.{u}} (g : G ⟶ Q) [IsOpenImmersion g], IsClosed (Set.range g.base) →
    ∀ σ : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups G, (∀ i < σ.length, σ.center i ≠ ⊤) →
      ∃ H : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups Q, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence g σ H ∧
        ∀ i < H.length, ((H.center i).support : Set (H.schemeAt i)) ⊆
          Set.range (pullback.snd g (H.projectionToBase i)).base

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SequenceConditions
