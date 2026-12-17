import Desingularization.LogResolution.FFiniteResolution.ResolutionByOneBlowupDefinitions
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open AlgebraicGeometry CategoryTheory Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

def ExistsRegularSncBlowup (k : Type u) [Field k] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (a.support : Set X) ⊆ Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus X ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      Dense (U : Set X) ∧ IsIso (π ∣_ U) ∧ (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)) ∧
      Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (π ⁻¹ᵁ U)

def OneBlowupResolutionOfThickLocalUniformization (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], Desingularization.LogResolution.ThickLocalUniformization.IsFFinite k p → (∀ n, Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n) → ExistsRegularSncBlowup k

theorem reducedSncResolutionByOneBlowup_of_oneBlowupResolution (h1 : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThickAllDegrees.{u} p)
    (h2 : ∀ (p : ℕ) [Fact p.Prime], OneBlowupResolutionOfThickLocalUniformization.{u} p) :
    Desingularization.LogResolution.FFiniteRings.QuasiExcellentResolution.ReducedSncResolutionByOneBlowupOverFFiniteField.{u} := by
  intro k _ p _ _ hk X f _ _ _ _
  exact h2 p k hk (fun n => h1 p n) X f

theorem reducedResolutionByOneBlowup_of_reducedSnc (h : Desingularization.LogResolution.FFiniteRings.QuasiExcellentResolution.ReducedSncResolutionByOneBlowupOverFFiniteField.{u}) :
    Desingularization.LogResolution.FFiniteRings.QuasiExcellentResolution.ReducedResolutionByOneBlowupOverFFiniteField.{u} := by
  intro k _ p _ _ hk X f _ _ _ _
  have h' := h k p hk X f
  refine h'.elim fun a h' => h'.elim fun W h' => h'.elim fun π h' => h'.elim fun U h' => ?_
  exact ⟨a, W, π, U, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.1, h'.2.2.2.2.2.2.1⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
