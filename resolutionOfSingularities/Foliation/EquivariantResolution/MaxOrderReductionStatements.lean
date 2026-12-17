import Mathlib
import Foliation.EquivariantResolution.LiftInductionStatements
import ResolutionCharZero.Principalization.MarkedOrderReduction.OrderReduction
import ResolutionCharZero.Principalization.Monomial.Monomial

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

def LiftsAlongConcat : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (s : BlowupData X)
    (t : BlowupData (s.obj s.length)) (θ : SchemeDerivation k X p)
    (θs : ∀ i : ℕ, SchemeDerivation k (s.obj i) (BlowupData.proj s i ≫ p)),
    (θs 0).IsLift s.isoZero.hom θ →
    (∀ i, i < s.length → (θs i).Preserves (s.center i) ∧ (θs (i + 1)).IsLift (s.map i) (θs i)) →
    LiftsAlongBlowupSeq t.toSeq (BlowupData.proj s s.length ≫ p) (θs s.length) →
    LiftsAlongBlowupSeq (s.concat t).toSeq p θ

def MonomialIdealPreserved : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p)
    (E : List X.IdealSheafData) (M : X.IdealSheafData),
    IsMonomialIn E M → (∀ D ∈ E, θ.Preserves D) → θ.Preserves M

def CenterIdealPreserved : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsNoetherian Y]
    (θ : SchemeDerivation k Y p) (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData),
    (∀ D ∈ L, θ.Preserves D) → θ.Preserves (centerIdeal I m L)

def MonomialPrincipalizationLiftsDerivations : Prop :=
  ∀ (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u}), T.Valid → DerivationsLiftAlongMarkedSeq T (monomialPrincipalization hinv T)

end Foliation.EquivariantResolution
