import Mathlib
import Foliation.EquivariantResolution.LiftInductionStatements
import Foliation.EquivariantResolution.BlowupLiftStatements
import Foliation.EquivariantResolution.DerivationSheafStatement
import Foliation.EquivariantResolution.DerivationLiftLocalIsoStatement
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedStep

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

def LiftPreservesKer : Prop :=
  ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) [QuasiCompact f]
    (θ : SchemeDerivation k X p) (θY : SchemeDerivation k Y q), θY.IsLift f θ → θ.Preserves f.ker

def ExistsUniqueLiftToClosedImmersion : Prop :=
  ∀ (k : Type u) [Field k] (X S : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (f : S ⟶ X)
    [IsClosedImmersion f] (θ : SchemeDerivation k X p), θ.Preserves f.ker →
      ∃! θbar : SchemeDerivation k S (f ≫ p), θbar.IsLift f θ

def IsLiftCancelClosedImmersion : Prop :=
  ∀ (k : Type u) [Field k] (X S Y : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (q : S ⟶ Spec (CommRingCat.of k)) (r : Y ⟶ Spec (CommRingCat.of k)) (f : S ⟶ X) [IsClosedImmersion f]
    (g : Y ⟶ S) (θ : SchemeDerivation k X p) (θbar : SchemeDerivation k S q) (η : SchemeDerivation k Y r),
    θbar.IsLift f θ → η.IsLift (g ≫ f) θ → η.IsLift g θbar

def LiftsAlongEmptyBlowupSeq : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p),
    LiftsAlongBlowupSeq (emptyBlowupSeq X) p θ

def LiftsAlongPrependIdentityBlowup : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (hZ : Desingularization.Blowup.IsBlowupAlongIdealSheaf (𝟙 X) Z) (d : BlowupData X) (θ : SchemeDerivation k X p),
    θ.Preserves Z → LiftsAlongBlowupSeq d.toSeq p θ → LiftsAlongBlowupSeq (BlowupData.prepend Z hZ d).toSeq p θ

def LiftsAlongAmbientTower : Prop :=
  ∀ (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (hno : BlowupOfNoetherianIsNoetherian.{u})
    (k : Type u) [Field k] (S X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X)
    [IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X] (s : BlowupSeq S)
    (hcen : ∀ i, i < (BlowupData.ofSeq s).length → ∀ W ∈ irreducibleComponents ↥((BlowupData.ofSeq s).obj i),
      ¬ W ⊆ (((BlowupData.ofSeq s).center i).support : Set ↥((BlowupData.ofSeq s).obj i)))
    (θ : SchemeDerivation k X p) (θbar : SchemeDerivation k S (ι ≫ p)),
    θbar.IsLift ι θ → LiftsAlongBlowupSeq s (ι ≫ p) θbar →
      LiftsAlongBlowupSeq (ambientTower ι (BlowupData.ofSeq s) hres hno hcen).toSeq p θ

def DivisorReductionPreIdealPreserved : Prop :=
  ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (j : ℕ) (hj : j < T.boundary.length)
    (θ : SchemeDerivation T.base T.scheme T.structMap),
    θ.Preserves (T.boundary.get ⟨j, hj⟩) → θ.Preserves (DivisorRedStep.preIdeal T j hj)

end Foliation.EquivariantResolution
