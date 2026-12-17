import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.FaceClosedAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricOrder
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.OrderExistence
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.order_exists_of_resolution_finiteness_gluing (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LocalResolutionExists) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.ExistsNaturalBarycentricAtlas.{u}) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.AtlasConesFiniteFaceClosed.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.AdmissibleGluing.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleOrderRuleExists.{u} := by
  obtain ⟨Bary, hBary'⟩ := hB
  have hBary := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.barycentricNatural_of_naturalWithCardinality hBary'
  have hex : ∀ T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T → ∃ d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.OrderData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsAdmissibleOrderData Bary T d := by
    intro T hT
    obtain ⟨hfin, hok, hface⟩ := hF Bary hBary' T hT
    obtain ⟨ψ, hψ⟩ := hL _ hfin hok hface
    obtain ⟨N, D, hd⟩ := hG Bary hBary' T hT ψ hψ
    exact ⟨⟨ψ, N, D⟩, hT, hd⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule Bary, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T M M' _ _ hM hM' hTM hTM' e u'
    by_cases h : ∃ d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.OrderData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsAdmissibleOrderData Bary T d
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_eq Bary T M' hTM' hM' h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_eq Bary T M hTM hM h]
      obtain ⟨e1, e2⟩ := hBary.2.1 M M' hM hM' e u'
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.order, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction]
      rw [e1, e2]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_of_not_finite Bary T M' h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_of_not_finite Bary T M h]
  · intro T M _
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_one Bary T M
  · intro T M M' _ _ _ hM hM' hTM hTM' q hq u'
    by_cases h : ∃ d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.OrderData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsAdmissibleOrderData Bary T d
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_eq Bary T M' hTM' hM' h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_eq Bary T M hTM hM h]
      obtain ⟨e1, e2⟩ := hBary.2.2 M M' hM hM' q hq u'
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.order, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction]
      rw [e1, e2]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_of_not_finite Bary T M' h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_of_not_finite Bary T M h]
  · intro T M _ hT hM hTM
    have h := hex T hT
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_eq Bary T M hTM hM h]
    exact ((Classical.choose_spec h).2 M hTM hM).2.1
  · intro T M _ hT hM hTM
    have h := hex T hT
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_centerSet Bary T M hTM hM h]
    exact ((Classical.choose_spec h).2 M hTM hM).2.2.1
  · intro T M _ hT hM hTM
    have h := hex T hT
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.barycentricOrderRule_centerSet Bary T M hTM hM h]
    exact ((Classical.choose_spec h).2 M hTM hM).2.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.order_exists_of_resolution_barycentric_gluing (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LocalResolutionExists) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.ExistsNaturalBarycentricAtlas.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.AdmissibleGluing.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleOrderRuleExists.{u} :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.order_exists_of_resolution_finiteness_gluing hL hB _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.atlas_cones_finite_face_closed hG

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.OrderExistence
