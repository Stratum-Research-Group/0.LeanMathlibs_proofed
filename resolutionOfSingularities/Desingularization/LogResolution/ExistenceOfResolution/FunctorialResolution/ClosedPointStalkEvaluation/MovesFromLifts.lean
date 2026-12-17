import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.GermsMatchingChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Uniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderPointMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderTruncation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.MovesFromLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.move_of_lift_existence {p : ℕ} [Fact p.Prime] (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.PointLiftExistence.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderPointMoves.{u} p := by
  intro Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ hgv O _ _ _ Vp hAC hSF χ' j' hch' himg1 hU hτ0 hτm hφ
    j Jg hj himg hGG h
  obtain ⟨φ0, hloc, hval, hI⟩ := hφ
  obtain ⟨hc, hgerm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.germs_match_chart_sections p Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ
  obtain ⟨w, Ψ, hw, hloc', hmv, hcol⟩ := hE Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ hgv O Vp hAC hSF
    χ' j' hch' himg1 hU hτ0 hτm φ0 hloc hval hI j Jg hj himg hGG h
  have hred : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction _ _ _).comp Ψ = (Ideal.quotEquivOfEq h).toRingHom.comp φ0 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.point_lift_uniqueness p Tr κ Er U hH hC x hx1 hx2 U0 χ M AA gv τ Tl g hx hoi hD hτ hgv O Vp hAC hSF χ' j' hch' himg1 hU hτ0 hτm
      φ0 hloc hval hI j hj himg h hc _ hloc' (fun s => by rw [RingHom.comp_apply, hmv hc s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.reduction_firstOrderQuotientMap hGG])
  have hred' : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction _ _ _ (Ψ a) = Ideal.quotEquivOfEq h (φ0 a) := fun a => RingHom.congr_fun hred a
  refine ⟨w, Ψ, hw, ?_, ?_, ?_, ?_, hcol⟩
  · rw [hred]
    exact ⟨fun a ha => hloc.map_nonunit a ((isUnit_map_iff (Ideal.quotEquivOfEq h) _).1 ha)⟩
  · intro s
    rw [hred', hval]
  · intro k
    rw [hgerm k, hmv hc (g k), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap_apply hGG]
  · intro a ha
    rw [hred', hI a ha, map_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ClosedPointStalkEvaluation.MovesFromLifts
