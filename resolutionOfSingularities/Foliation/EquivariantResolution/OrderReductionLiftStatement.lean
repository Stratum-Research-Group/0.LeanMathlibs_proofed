import Mathlib
import Foliation.EquivariantResolution.LiftInductionStatements
import Foliation.EquivariantResolution.MaxContactLemmaStatements
import Foliation.EquivariantResolution.DerivationLiftLocalIsoStatement
import Foliation.EquivariantResolution.MaxOrderReductionStatements
import ResolutionCharZero.Principalization.OrderReduction.MaxContactBody
import ResolutionCharZero.Principalization.Seq.ControlledFamily
import ResolutionCharZero.Coordinates.ChartRing
import ResolutionCharZero.MaximalContact.AdmissibleHypersurface
import ResolutionCharZero.MaximalContact.BalancedInvariant
import ResolutionCharZero.MaximalContact.Tuning

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

def LiftsAlongBlowupData {k : Type u} [Field k] {X : Scheme.{u}} (d : BlowupData X)
    (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p) : Prop :=
  ∃ θs : ∀ i : ℕ, SchemeDerivation k (d.obj i) (d.proj i ≫ p),
    (θs 0).IsLift d.isoZero.hom θ ∧
    ∀ i, i < d.length → (θs i).Preserves (d.center i) ∧ (θs (i + 1)).IsLift (d.map i) (θs i)

def LiftsAlongBlowupDataIffSeq : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p),
    (∀ d : BlowupData X, LiftsAlongBlowupSeq d.toSeq p θ ↔ LiftsAlongBlowupData d p θ) ∧
    (∀ s : BlowupSeq X, LiftsAlongBlowupData (BlowupData.ofSeq s) p θ ↔ LiftsAlongBlowupSeq s p θ)

def OpensCoprodDescIsLocalIso : Prop :=
  ∀ (Y : Scheme.{u}) (ι : Type u) (U : ι → Y.Opens) (y : opensCoprod Y U),
    ∃ V : (opensCoprod Y U).Opens, y ∈ V ∧ IsOpenImmersion (V.ι ≫ opensCoprodDesc Y U)

def EtaleChartCoordDerivationExists : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (n : ℕ)
    (c : EtaleChart p U n) (t : Fin n),
    ∃ δ : SchemeDerivation k U.toScheme (U.ι ≫ p),
      ∀ (V : U.toScheme.affineOpens) (s : Fin n),
        δ.der V ((c.map.appLE ⊤ V.1 le_top).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s))) = if s = t then 1 else 0

def ExistsFiniteAffineSNCChartCover : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData),
    CompactSpace X → (∀ x : X, IsSNCPositionAt p E x) →
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → X.Opens), iSup U = ⊤ ∧
      ∀ α : ι, IsAffineOpen (U α) ∧
        ∃ (m : ℕ) (c : EtaleChart p (U α) m) (a : ℕ → Option (Fin m)),
          (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
          (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal (E[i]'h) (U α) = ⊤) ∧
          (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
            restrictIdeal (E[i]'h) (U α) = c.coordIdeal {t})

def StageDivisorIsDivisorRedSpec : Prop :=
  ∀ (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n j : ℕ),
    IsDivisorRedSpec (fun d => d ≤ n) j ((kollarRules hres).stageDivisor n j)
      ((kollarRules hres).stageIn n).maxOrderRed

def AdmissibleHypersurfaceLeDerivIdealIter : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (A H : X.IdealSheafData) (m : ℕ), 1 ≤ m →
    IsAdmissibleHypersurface k p A m H → H ≤ derivIdealSheafIter k p (m - 1) A

def IsMarkedAlongSeq {k : Type u} [Field k] {X : Scheme.{u}} (s : BlowupSeq X) (p : X ⟶ Spec (CommRingCat.of k))
    (W : X.IdealSheafData) (μ : ℕ) : Prop :=
  ∃ (Ws : ∀ i : ℕ, (s.obj i).IdealSheafData) (Es : ∀ i : ℕ, List (s.obj i).IdealSheafData),
    Ws 0 = W.comap s.isoZero.hom ∧
    (∀ i, i ≤ s.length → IsLocallyNoetherian (s.obj i)) ∧
    ∀ i, i < s.length →
      HasSNCWith (s.structMap i ≫ p) (s.center i) (Es i) ∧
      ((s.center i).support : Set ↥(s.obj i)) ⊆ coSupport (Ws i) μ ∧
      Desingularization.Blowup.exceptionalIdeal (s.blowupMap i) (s.center i) ^ μ * Ws (i + 1) = (Ws i).comap (s.blowupMap i)

def LiftsAlongMarkedSeqOfDifferenceInDerivIdealIter : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (s : BlowupSeq X) (W : X.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    IsMarkedAlongSeq s p W μ →
    ∀ θ θ' : SchemeDerivation k X p, LiftsAlongBlowupSeq s p θ' →
      LocallyInIdealDerivations (SchemeDerivation.sub θ θ') (derivIdealSheafIter k p (μ - 1) W) → LiftsAlongBlowupSeq s p θ

def IsMarkedAlongSeqOfBlowupDataIsMarked : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSeq X) (W : X.IdealSheafData) (μ : ℕ) (E : List X.IdealSheafData),
    (BlowupData.ofSeq s).IsMarked p W μ E → IsMarkedAlongSeq s p W μ

def IsMarkedAlongSeqStrictPullbackOfLocalIso : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (h : X' ⟶ X),
    (∀ x : X', ∃ V : X'.Opens, x ∈ V ∧ IsOpenImmersion (V.ι ≫ h)) →
    ∀ (s : BlowupSeq X) (s' : BlowupSeq X') (W : X.IdealSheafData) (μ : ℕ),
      IsStrictPullbackSeq h s' s → IsMarkedAlongSeq s p W μ → IsMarkedAlongSeq s' (h ≫ p) (W.comap h) μ

def SigmaDerivationsGlue : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type u) (F : ι → Scheme.{u}) (q : (∐ F) ⟶ Spec (CommRingCat.of k))
    (θα : ∀ α, SchemeDerivation k (F α) (Sigma.ι F α ≫ q)),
    ∃ Θ : SchemeDerivation k (∐ F) q, ∀ α, (θα α).IsLift (Sigma.ι F α) Θ

def SigmaPreservesOfSummands : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type u) (F : ι → Scheme.{u}) (q : (∐ F) ⟶ Spec (CommRingCat.of k))
    (Θ : SchemeDerivation k (∐ F) q) (θα : ∀ α, SchemeDerivation k (F α) (Sigma.ι F α ≫ q)),
    (∀ α, (θα α).IsLift (Sigma.ι F α) Θ) → ∀ J : (∐ F).IdealSheafData,
      (∀ α, (θα α).Preserves (J.comap (Sigma.ι F α))) → Θ.Preserves J

def SigmaLocallyInIdealDerOfSummands : Prop :=
  ∀ (k : Type u) [Field k] (ι : Type u) (F : ι → Scheme.{u}) (q : (∐ F) ⟶ Spec (CommRingCat.of k))
    (Θ : SchemeDerivation k (∐ F) q) (θα : ∀ α, SchemeDerivation k (F α) (Sigma.ι F α ≫ q)),
    (∀ α, (θα α).IsLift (Sigma.ι F α) Θ) → ∀ N : (∐ F).IdealSheafData,
      (∀ α, LocallyInIdealDerivations (θα α) (N.comap (Sigma.ι F α))) → LocallyInIdealDerivations Θ N

def ExistsChartCorrectedDerivation : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (U : X.Opens), IsAffineOpen U →
    ∀ (m : ℕ) (c : EtaleChart p U m) (E : List X.IdealSheafData) (a : ℕ → Option (Fin m)),
    (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) →
    (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal (E[i]'h) U = ⊤) →
    (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t → restrictIdeal (E[i]'h) U = c.coordIdeal {t}) →
    ∀ (H : X.IdealSheafData) (F : List X.IdealSheafData), E = H :: F →
    ∀ (W : X.IdealSheafData) (μ : ℕ), 1 ≤ μ → H ≤ derivIdealSheafIter k p (μ - 1) W →
    ∀ θ : SchemeDerivation k X p, θ.Preserves W → (∀ D ∈ F, θ.Preserves D) →
    ∀ θU : SchemeDerivation k U.toScheme (U.ι ≫ p), θU.IsLift U.ι θ →
      ∃ θ' : SchemeDerivation k U.toScheme (U.ι ≫ p),
        (∀ s : ℕ, θ'.Preserves ((tunedSheaf k p W μ s).comap U.ι)) ∧
        (∀ D ∈ E, θ'.Preserves (D.comap U.ι)) ∧
        LocallyInIdealDerivations (SchemeDerivation.sub θU θ') ((derivIdealSheafIter k p (μ - 1) W).comap U.ι)

end Foliation.EquivariantResolution
