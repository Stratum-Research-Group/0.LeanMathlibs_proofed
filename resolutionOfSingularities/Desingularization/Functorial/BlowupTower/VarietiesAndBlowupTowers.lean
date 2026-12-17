import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.Functorial

open Desingularization.SingleBlowup.BlowupResolutions

structure Variety (k : Type u) [Field k] where
  scheme : Scheme.{u}
  structureMap : scheme ⟶ Spec (CommRingCat.of k)
  reduced : IsReduced scheme
  separated : IsSeparated structureMap
  locally_of_finite_type : LocallyOfFiniteType structureMap
  quasi_compact : QuasiCompact structureMap

structure BlowupTower (X : Scheme.{u}) where
  stage : ℕ → Scheme.{u}
  toBase : ∀ i, stage i ⟶ X
  blowupMap : ∀ i, stage (i + 1) ⟶ stage i
  center : ∀ i, (stage i).IdealSheafData
  isIso_toBase_zero : IsIso (toBase 0)
  blowupMap_comp_toBase : ∀ i, blowupMap i ≫ toBase i = toBase (i + 1)
  isBlowup : ∀ i, Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (blowupMap i) (center i)

def HasFunctorialResolution : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p],
    ∃ T : ∀ V : Desingularization.Functorial.Variety k, Desingularization.Functorial.BlowupTower V.scheme,
      (∀ V : Desingularization.Functorial.Variety k, ∃ R : V.scheme.Opens, (∀ x : V.scheme, x ∈ R ↔ IsRegularLocalRing (V.scheme.presheaf.stalk x)) ∧
        ∀ i : ℕ,
          ((((T V).center i).support : Set ((T V).stage i)) ⊆ (T V).toBase i ⁻¹' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme) ∧
          IsNowhereDense (((T V).center i).support : Set ((T V).stage i)) ∧
          (topologicalKrullDim V.scheme ≤ (i : WithBot ℕ∞) → (T V).center i = ⊤) ∧
          (topologicalKrullDim V.scheme ≤ (i : WithBot ℕ∞) →
            ∀ y : (T V).stage i, IsRegularLocalRing (((T V).stage i).presheaf.stalk y)) ∧
          IsProper ((T V).toBase i) ∧ IsReduced ((T V).stage i) ∧ Dense (((T V).toBase i ⁻¹ᵁ R : ((T V).stage i).Opens) : Set ((T V).stage i)) ∧
          IsIso ((T V).toBase i ∣_ R)) ∧
      ∀ (V V' : Desingularization.Functorial.Variety k) (f : V'.scheme ⟶ V.scheme), Smooth f → f ≫ V.structureMap = V'.structureMap →
        ∃ g : ∀ i, (T V').stage i ⟶ (T V).stage i,
          ∀ i, IsPullback (g i) ((T V').toBase i) ((T V).toBase i) f ∧
            (∀ h : (T V').stage i ⟶ (T V).stage i, h ≫ (T V).toBase i = (T V').toBase i ≫ f → h = g i) ∧
            (T V').blowupMap i ≫ g i = g (i + 1) ≫ (T V).blowupMap i ∧
            (T V').center i = ((T V).center i).comap (g i)

end Desingularization.Functorial
