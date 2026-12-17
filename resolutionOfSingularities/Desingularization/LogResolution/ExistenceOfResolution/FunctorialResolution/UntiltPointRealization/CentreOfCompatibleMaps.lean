import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ImageOfClosedPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.StalkMapSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.CentreOfCompatibleMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isCentre_map_of_compatible {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {k Kf : Type u} [CommRing k] [Field Kf] [Algebra k Kf] [FaithfulSMul k Kf]
    [Algebra k (WittVector p O)] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k Kf)
    (M' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S' k Kf) (f : S' ⟶ S) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' f) (x' : S') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k Kf)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M'.point x')) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point (f.base x')) := by
  have hmem : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (f.base x') a = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M' x' ((f.stalkMap x').hom a) :=
    fun a => (hc x' a).symm
  have hle : M.point (f.base x') ≤ M'.point x' := by
    intro z hz
    obtain ⟨a, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_point M).1 hz
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_point M').2 ⟨_, (hmem a).symm⟩
  refine ⟨hle.trans h.1, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 z (hle hz)
  refine ⟨h1, h2.trans (not_congr ?_)⟩
  obtain ⟨a, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_point M).1 hz
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M'.point x') (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (f.base x') a) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point (f.base x')) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (f.base x') a)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff, hmem, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff, isUnit_map_iff]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.CentreOfCompatibleMaps
