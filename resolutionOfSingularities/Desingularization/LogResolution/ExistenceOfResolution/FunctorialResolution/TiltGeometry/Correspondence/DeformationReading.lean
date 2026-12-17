import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.UniformizerSpans
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.DeformationReading
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.deformation_reading (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) {Q R : Type u} [CommRing Q] [CommRing R]
    (EV : Localization.Away D.deformation.h₀ →+* Q) (κ : Q →+* R)
    (Ψ : Localization.Away (Ideal.Quotient.mk (Ideal.span {D.deformation.FFn}) D.deformation.g) →+* R)
    (hπ0 : Ψ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {D.deformation.FFn}) (D.deformation.ι₁ (∏ k, D.chart.C.coord k ^ D.chart.C.α k)))) = 0)
    (hC : ∀ z : D.chart.S, Ψ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {D.deformation.FFn}) (D.deformation.ι₁ z))) =
      κ (EV (algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ z : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p D.chart.C) :
        MvPolynomial (Fin D.baseChart.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p D.chart.C)))))
    (hX : ∀ i, Ψ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {D.deformation.FFn}) (D.deformation.bv i))) =
      κ (EV (algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin D.baseChart.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p D.chart.C))))) :
    ∀ x, Ψ x = κ (EV (D.deformation.modπ (Ideal.Quotient.mk _ x))) := by
  let Ψ' := Ideal.Quotient.lift _ Ψ (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hπ0, mul_zero])
  have hΨ' : ∀ x, Ψ' (Ideal.Quotient.mk _ x) = Ψ x := fun x => Ideal.Quotient.lift_mk _ _ _
  have hext : Ψ'.comp D.deformation.modπ.symm.toRingHom = κ.comp EV := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D.deformation.h₀)
    apply MvPolynomial.ringHom_ext
    · intro r
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
      have e1 := (D.deformation.modπ.symm_apply_eq).2 (D.deformation.hmod_s z).symm
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [e1, hΨ', hC z]
    · intro i
      have e1 := (D.deformation.modπ.symm_apply_eq).2 (D.deformation.hmod_b i).symm
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [e1, hΨ', hX i]
  intro x
  have e := RingHom.congr_fun hext (D.deformation.modπ (Ideal.Quotient.mk _ x))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] at e
  rw [← e, hΨ']

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.Correspondence.DeformationReading
