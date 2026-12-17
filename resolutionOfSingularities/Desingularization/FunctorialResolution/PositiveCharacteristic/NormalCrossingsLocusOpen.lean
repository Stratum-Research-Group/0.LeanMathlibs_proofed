import Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.InitialTowerRule
import Desingularization.FunctorialResolution.RegularParameterNeighborhoods.NormalCrossingsNeighborhoods
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Mathlib
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsLocusOpen
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isOpen_normalCrossingsLocus : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsLocusOpen.{u} := by
  intro k _ _ X s hs ι B I hB hfin
  have := hs
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨W, hWo, hxW, hW⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_nbhd_normalCrossings k X s B I hB hfin x hx
  exact ⟨W, hW, hWo, hxW⟩

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isClosed_singularImage : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u} := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isClosed_singularImage_of_isOpen_normalCrossingsLocus _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isOpen_normalCrossingsLocus

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsLocusOpen
