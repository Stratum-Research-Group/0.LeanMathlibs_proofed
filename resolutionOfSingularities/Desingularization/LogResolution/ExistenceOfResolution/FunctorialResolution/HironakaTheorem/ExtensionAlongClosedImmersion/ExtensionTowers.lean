import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.PartialExtensions
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.ExtensionTowers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section

variable {G Q : Scheme.{u}} (g : G ⟶ Q) [IsOpenImmersion g] [QuasiCompact g] (σ : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups G)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension : (i : ℕ) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension g σ i
  | 0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.initialExtension
  | i + 1 => (partialExtension i).next

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extensionTower : ℕᵒᵖ ⥤ Scheme.{u} :=
  Functor.ofOpSequence (X := fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).carrier) (fun i => _root_.Desingularization.Blowup.blowup.proj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).center)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extensionTower_map_succ (i : ℕ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extensionTower g σ).map (homOfLE (Nat.le_succ i)).op = _root_.Desingularization.Blowup.blowup.proj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).center :=
  Functor.ofOpSequence_map_homOfLE_succ _ i

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups Q where
  length := σ.length
  tower := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extensionTower g σ
  isoZero := Iso.refl Q
  center i := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).center
  isBlowup i _ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extensionTower_map_succ]
    exact _root_.Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq_blowupMap (i : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).transitionMapSucc i = _root_.Desingularization.Blowup.blowup.proj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).center :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extensionTower_map_succ g σ i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq_structMap (i : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).toBase := by
  induction i with
  | zero =>
    show (𝟙 Q : Q ⟶ Q) ≫ 𝟙 Q = 𝟙 Q
    exact Category.id_comp _
  | succ i ih =>
    rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).transitionMap_comp_projectionToBase (Nat.le_succ i), ih]
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extensionTower g σ).map (homOfLE (Nat.le_succ i)).op ≫ _ = _root_.Desingularization.Blowup.blowup.proj _ ≫ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extensionTower_map_succ]
    rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.ExtensionTowers
