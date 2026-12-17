import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecomposition
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.RegularSncBlowups
universe u

def supportCompl {X : Scheme.{u}} (I : X.IdealSheafData) : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩

variable (k : Type u) [Field k]

def ExistsIntegralComponentDecomposition : Prop := ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsReduced X] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f],
  ∃ (m : ℕ) (Z : Fin m → Closeds X),
    (∀ i, IsIntegral (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme) ∧
    (⨅ i, Scheme.IdealSheafData.vanishingIdeal (Z i)) = ⊥ ∧ (∀ x : X, ∃ i, x ∈ Z i) ∧
    IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} ∧
    Dense {x : X | IsRegularLocalRing (X.presheaf.stalk x)} ∧
    ∀ i (y : (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme),
      (IsRegularLocalRing (X.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.base y)) ↔
        (IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme.presheaf.stalk y) ∧
          ∀ j ≠ i, (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.base y ∉ Z j))

end Desingularization.SemistableReduction.RegularSncBlowups

