import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.AffineWholeSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseToNorm
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.gammaSpecIso_inv_hom_apply (R : Type u) [CommRing R] (z : Γ(Spec (CommRingCat.of R), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).hom z) = z := by
  rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.specMap_appLE_eq {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (e) (x : R) :
    ((Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ e).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv x) =
      (Scheme.ΓSpecIso (CommRingCat.of R')).inv (φ x) := by
  have h1 : (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ e = (Spec.map (CommRingCat.ofHom φ)).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  rw [h1, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.mem_comap_specMap {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') {Y : Scheme.{u}}
    (l : Spec (CommRingCat.of R) ⟶ Y) (K : Y.IdealSheafData) (x : R)
    (hx : (Scheme.ΓSpecIso (CommRingCat.of R)).inv x ∈ (K.comap l).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R)) :
    (Scheme.ΓSpecIso (CommRingCat.of R')).inv (φ x) ∈
      (K.comap (Spec.map (CommRingCat.ofHom φ) ≫ l)).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R') := by
  rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R')
    (fun _ _ => trivial)]
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.specMap_appLE_eq φ (fun _ _ => trivial) x]
  exact Ideal.mem_map_of_mem _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.exists_of_mem_comap_specMap {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')
    (hφ : Function.Surjective φ) {Y : Scheme.{u}} (l : Spec (CommRingCat.of R) ⟶ Y) (K : Y.IdealSheafData) (y : R')
    (hy : (Scheme.ΓSpecIso (CommRingCat.of R')).inv y ∈
      (K.comap (Spec.map (CommRingCat.ofHom φ) ≫ l)).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R')) :
    ∃ x : R, (Scheme.ΓSpecIso (CommRingCat.of R)).inv x ∈ (K.comap l).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R) ∧ φ x = y := by
  rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R')
    (fun _ _ => trivial)] at hy
  have hz' : ∀ z : Γ(Spec (CommRingCat.of R), ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).hom z) = z := by
    intro z; rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  have hsurj : Function.Surjective ((Spec.map (CommRingCat.ofHom φ)).appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R').1
      (by intro _ _; trivial)).hom := by
    intro w
    obtain ⟨x, hx⟩ := hφ ((Scheme.ΓSpecIso (CommRingCat.of R')).hom w)
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv x, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.specMap_appLE_eq φ (by intro _ _; trivial) x).trans ?_⟩
    rw [hx]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.gammaSpecIso_inv_hom_apply R' w
  obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hy
  · refine ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).hom z, (hz' z).symm ▸ hz, ?_⟩
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of R')).inv (φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom z)) =
        (Scheme.ΓSpecIso (CommRingCat.of R')).inv y := by
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.specMap_appLE_eq φ (by intro _ _; trivial) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom z)).symm.trans ?_
      refine (congrArg ((Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ (by intro _ _; trivial)).hom (hz' z)).trans ?_
      exact hzy
    have h4 := congrArg (Scheme.ΓSpecIso (CommRingCat.of R')).hom.hom h3
    rwa [← CommRingCat.comp_apply _ (Scheme.ΓSpecIso (CommRingCat.of R')).hom, Iso.inv_hom_id,
      CommRingCat.id_apply, ← CommRingCat.comp_apply _ (Scheme.ΓSpecIso (CommRingCat.of R')).hom, Iso.inv_hom_id,
      CommRingCat.id_apply] at h4

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.norm_bound_of_pointwise {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ}
    (Φ : MvPowerSeries (Fin n) (WittVector p O)) (ξ : WittVector p O) (hξ : MvPowerSeries.constantCoeff Φ = ξ)
    {Y : Scheme.{u}} (l : Spec (CommRingCat.of (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})) ⟶ Y)
    (K : Y.IdealSheafData) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormBound Vp Φ l K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBound Vp Φ ξ l K := by
  intro F hF ε ψ hψ
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.MemPulledIdealAtPoint (ψ Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.ballPointMorphism Φ ψ ≫ l) K (ψ F) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.mem_comap_specMap (Ideal.quotientMap (Ideal.span {ψ Φ}) ψ.toRingHom
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) l K _ hF
  obtain ⟨b, hb, hle⟩ := h ε ψ hψ (ψ F) h1
  have hsurj : Function.Surjective (Ideal.quotientMap (Ideal.span {MvPowerSeries.constantCoeff Φ})
      (MvPowerSeries.constantCoeff (R := WittVector p O))
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) :=
    Ideal.quotientMap_surjective (fun a => ⟨MvPowerSeries.C a, MvPowerSeries.constantCoeff_C _⟩)
  obtain ⟨x, hx, hxb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.exists_of_mem_comap_specMap _ hsurj l K (Ideal.Quotient.mk _ b) hb
  obtain ⟨F', rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨F', hx, ?_⟩
  have hm : b - MvPowerSeries.constantCoeff F' ∈ Ideal.span {MvPowerSeries.constantCoeff Φ} := by
    rw [← Ideal.Quotient.eq]; exact hxb.symm
  rw [← hξ]
  exact hle.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span Vp hm).le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.tower_norm_bound_of_pointwise (p : ℕ) [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseNormBoundOnTower.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundOnTower.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL
  obtain ⟨h1, h2⟩ := hP Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hG, -⟩ := hL
  have hξ : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ κ.N) (χ.C.equation p)) = j (χ.C.equation p) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval, hG.1]
  exact ⟨fun i hi l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.norm_bound_of_pointwise Vp _ _ hξ l _ (h1 i hi l hl),
    fun i hi l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.norm_bound_of_pointwise Vp _ _ hξ l _ (h2 i hi l hl)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.PointwiseToNorm
