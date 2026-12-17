import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.ReductionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.AwayLiftOfOpenImmersion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.QuotientLiftMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.SpecMapOpenImmersion
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartOffCenter.Basic
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartOffCenter.natural_chart_off_center (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftOffBoundary.{u} p := by
  intro sB Bs s X ρ hO _hMC hE χ L γ hL hχ χB LB γB hLB hχB B hf hZ S₁ _ G₀
  obtain ⟨f, hf1, hf2⟩ := hf
  obtain ⟨-, hπ, ⟨U, hU, hiso⟩, -⟩ := hO
  have hsp := hL.2.2.2.2.1
  have hoff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.notMem_support_of_isUnit_monomial X.π χ hsp hZ
  haveI := hχ
  haveI := hχB
  haveI := hiso
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isOpenImmersion_specMap_of_off_center ρ X.π Bs.X.π hπ U hU χ χB f hf2 hoff
  have hfmk : ∀ sB, f (Ideal.Quotient.mk _ sB) = Ideal.Quotient.mk _ (B.L.Φ sB) := fun sB =>
    RingHom.congr_fun hf1 sB
  have he : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G₀) := by
    intro w
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨Ideal.Quotient.mk _ (G₀.ι₁ s), by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap]⟩
  have hef : (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G₀).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.quotientLiftMap G₀) = f := by
    apply Ideal.Quotient.ringHom_ext
    ext sB
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.quotientLiftMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.restriction_lift, hfmk]
  have hti : ∀ i ∈ χ.C.xs, IsUnit (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord i)) := by
    intro i hi
    have hdvd : χ.C.coord i ∣ ∏ j, χ.C.coord j ^ χ.C.α j :=
      dvd_trans (dvd_pow_self _ (by have := χ.C.α_pos i hi; omega))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact isUnit_of_dvd_unit (map_dvd _ hdvd) hZ
  have ha : ∀ i ∈ χ.C.xs, IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G₀ (Ideal.Quotient.mk _ (G₀.ι₁ (χ.C.coord i)))) := by
    intro i hi
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap]
    exact hti i hi
  obtain ⟨c, hc, tR, htR, hE', hunit⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_away_lift_of_openImmersion f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.quotientLiftMap G₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G₀) he hef χ.C.xs
    (fun i => Ideal.Quotient.mk _ (G₀.ι₁ (χ.C.coord i))) ha
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ g = 1 := hc
  have heA : (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g hg).comp (algebraMap _ _) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G₀ := by
    apply Ideal.Quotient.ringHom_ext
    ext z
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient_mk]
  have hE := hE' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g hg) heA
  classical
  refine ⟨g, tR.comp (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})), fun i => if h : i ∈ χ.C.xs then
    ↑(hunit i h).unit⁻¹ * tR (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord i)) else 0,
    hg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      map_zero]
  · intro sB
    rw [RingHom.comp_apply, ← hfmk, ← RingHom.comp_apply tR f, htR, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.quotientLiftMap_mk]
  · intro i hi
    simp only [dif_pos hi]
    refine ⟨((hunit i hi).unit⁻¹.isUnit).mul ((hti i hi).map tR), ?_⟩
    rw [RingHom.comp_apply, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  · intro s
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_numerator_of_restrictionAway G₀ g hg _ _ (hE _)
  · intro i hi
    simp only [dif_pos hi]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_numerator_of_restrictionAway G₀ g hg _ _ ?_
    have h1 : algebraMap (S₁ ⧸ Ideal.span {G₀.FFn})
        (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (χ.C.coord i))) *
          (↑(hunit i hi).unit⁻¹ * tR (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord i))) =
        tR (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord i)) := by
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have h2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g hg) h1
    rw [map_mul, hE, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap] at h2
    exact (hti i hi).mul_left_cancel (h2.trans (mul_one _).symm)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartOffCenter.Basic
