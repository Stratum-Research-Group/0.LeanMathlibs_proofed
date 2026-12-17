import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.ExtendedIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isPullback_comp_mono {C : Type*} [Category C] {P V Y : C} (f' : P ⟶ V) (ι : V ⟶ Y) [Mono ι] :
    IsPullback f' (𝟙 P) ι (f' ≫ ι) :=
  IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _ (fun s => s.snd)
    (fun s => by rw [← cancel_mono ι]; simpa using s.condition.symm)
    (fun s => by simp) (fun s m _ h2 => by simpa using h2))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.comap_fromSpec_extendIdeal {V : Scheme.{u}} [QuasiSeparatedSpace V] (U : V.affineOpens) (J : Ideal Γ(V, U.1)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.extendIdeal U J).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec = _root_.Desingularization.Blowup.specIdealSheaf J := by
  have : QuasiCompact ((_root_.Desingularization.Blowup.specIdealSheaf J).subschemeι ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec) := inferInstance
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have H := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    ((_root_.Desingularization.Blowup.specIdealSheaf J).subschemeι ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec) (_root_.Desingularization.Blowup.specIdealSheaf J).subschemeι (𝟙 _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isPullback_comp_mono _ _) W
  rw [Scheme.IdealSheafData.ker_subschemeι] at H
  rw [H]
  rfl

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.untiltPoint_eq_comp_fromSpec {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (h : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j h)) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom, CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.untiltIdealNorm_extendIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} [QuasiSeparatedSpace V] (U : V.affineOpens)
    (J : Ideal Γ(V, U.1)) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (h : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.extendIdeal U J) = sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j h '' (J : Set Γ(V, U.1))) := by
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.extendIdeal U J).comap χ.c)
  have e1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.extendIdeal U J).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) = _root_.Desingularization.Blowup.specIdealSheaf (I.map (Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))))) := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, Scheme.IdealSheafData.comap_comp]
    rw [hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have e2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.extendIdeal U J).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) = _root_.Desingularization.Blowup.specIdealSheaf (J.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j h)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.untiltPoint_eq_comp_fromSpec U χ j h, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.comap_fromSpec_extendIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have hII := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective (e1.symm.trans e2)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.extendIdeal U J) χ j I hI (j (χ.C.equation p)) rfl (RingHom.id _) (fun _ => rfl), RingHom.id_comp, hII,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.sSup_image_map_eq_sSup_image _ (fun a b => by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_add_le Vp _ a b) (fun a b => by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mul_le Vp _ a b)
      (fun a => by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp _ a), Set.image_image]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.ExtendedIdeals
