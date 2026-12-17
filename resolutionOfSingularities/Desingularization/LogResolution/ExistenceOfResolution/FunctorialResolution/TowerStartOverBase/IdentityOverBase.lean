import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CanonicalResolutionInCharZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.IdentityOverBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.isOverBase_id {p : ℕ} [Fact p.Prime] {sB : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsProperOverBase Bs Bs.X (𝟙 Bs.X.V) := by
  refine ⟨inferInstance, Category.id_comp _, (Scheme.IdealSheafData.comap_id _).symm, ?_, ?_⟩
  · exact ⟨Bs.X.π.support.compl, rfl, inferInstance⟩
  · refine ⟨⊤, Bs.X.V, 𝟙 _, 𝟙 _,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.isNormalizedBlowup_id_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isNormalScheme_of_isRegularLocalRing Bs.X.crs.2.2.2.2.1), ?_,
      inferInstance, Category.id_comp _⟩
    simp [Scheme.IdealSheafData.support_top]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.IdentityOverBase
