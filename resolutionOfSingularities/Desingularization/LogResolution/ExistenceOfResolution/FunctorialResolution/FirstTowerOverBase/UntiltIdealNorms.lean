import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.ExtendedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.UntiltIdealNorms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.quotientNorm_mul (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (a b : WittVector p O ⧸ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ (a * b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ b := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_eq_sSup (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (J : V.IdealSheafData) (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (h : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j h '' (J.ideal U : Set Γ(V, U.1))) := by
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J.comap χ.c)
  have e1 : J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) = _root_.Desingularization.Blowup.specIdealSheaf (I.map (Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))))) := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, Scheme.IdealSheafData.comap_comp]
    rw [hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have e2 : J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) = _root_.Desingularization.Blowup.specIdealSheaf ((J.ideal U).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j h)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.untiltPoint_eq_comp_fromSpec U χ j h, Scheme.IdealSheafData.comap_comp,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf J (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U), _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have hII := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective (e1.symm.trans e2)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp J χ j I hI (j (χ.C.equation p)) rfl (RingHom.id _) (fun _ => rfl), RingHom.id_comp, hII,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.sSup_image_map_eq_sSup_image _ (fun a b => by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_add_le Vp _ a b) (fun a b => by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mul_le Vp _ a b)
      (fun a => by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp _ a), Set.image_image]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_eq_of_span (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (J : V.IdealSheafData) (U : V.affineOpens)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (h : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1)
    (g : Γ(V, U.1)) (hg : J.ideal U = Ideal.span {g}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j h g := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_eq_sSup Vp J U χ j h, hg]
  apply IsGreatest.csSup_eq
  refine ⟨⟨g, Ideal.subset_span rfl, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.quotientNorm_mul Vp hj.2]
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j h c)
  push_cast
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltPoint_mem_basicOpen_of_isUnit {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (h : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) (a : Γ(V, U.1)) (hu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j h a))
    (z : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ V.basicOpen a := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.untiltPoint_eq_comp_fromSpec U χ j h]
  have hz : PrimeSpectrum.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j h) z ∈ PrimeSpectrum.basicOpen a := by
    rw [PrimeSpectrum.mem_basicOpen]
    intro hm
    exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)
  rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec_preimage_basicOpen] at hz
  exact hz

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.UntiltIdealNorms
