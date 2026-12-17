import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseToNorm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundToPointwise.PointwiseOfBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundToPointwise.pointwise_bound_of_bound {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ}
    (Φ : MvPowerSeries (Fin n) (WittVector p O)) (ξ : WittVector p O) (hξ : MvPowerSeries.constantCoeff Φ = ξ)
    {Y : Scheme.{u}} (l : Spec (CommRingCat.of (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})) ⟶ Y)
    (K : Y.IdealSheafData) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBound Vp Φ ξ l K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormBound Vp Φ l K := by
  intro ε ψ hψ a ha
  have hsurj : Function.Surjective (Ideal.quotientMap (Ideal.span {ψ Φ}) ψ.toRingHom
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) :=
    Ideal.quotientMap_surjective (fun a => ⟨MvPowerSeries.C a, by
      show ψ (algebraMap (WittVector p O) _ a) = a
      rw [AlgHom.commutes]; rfl⟩)
  obtain ⟨x, hx, hxa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.exists_of_mem_comap_specMap _ hsurj l K (Ideal.Quotient.mk _ a) ha
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨F', hF', hle⟩ := h F hx ε ψ hψ
  refine ⟨MvPowerSeries.constantCoeff F', ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.mem_comap_specMap (Ideal.quotientMap (Ideal.span {MvPowerSeries.constantCoeff Φ})
      (MvPowerSeries.constantCoeff (R := WittVector p O))
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) l K _ hF'
  · have hm : a - ψ F ∈ Ideal.span {ψ Φ} := by
      rw [← Ideal.Quotient.eq]
      exact hxa.symm
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span Vp hm, hξ]
    exact hle

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundToPointwise.pointwise_bound_on_tower_of_bound (p : ℕ) [Fact p.Prime] (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundOnTower.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormBoundOnTower.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL
  obtain ⟨h1, h2⟩ := hK Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hG, -⟩ := hL
  have hξ : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ κ.N) (χ.C.equation p)) = j (χ.C.equation p) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval, hG.1]
  exact ⟨fun i hi l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundToPointwise.pointwise_bound_of_bound Vp _ _ hξ l _ (h1 i hi l hl),
    fun i hi l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundToPointwise.pointwise_bound_of_bound Vp _ _ hξ l _ (h2 i hi l hl)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundToPointwise.PointwiseOfBound
