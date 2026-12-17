import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsOnStrictCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.residueHom (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p :=
  IsLocalization.lift (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (g := (ULift.ringEquiv.symm.toRingHom.comp (Int.castRingHom (ZMod p))).comp ULift.ringEquiv.toRingHom)
    (fun y => ((IsUnit.mem_submonoid_iff _).mp y.2).map ULift.ringEquiv.symm.toRingHom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.ringHom_ext_uliftInt {R : Type*} [Semiring R] (f g : ULift.{u} ℤ →+* R) : f = g := by
  have h : f.comp ULift.ringEquiv.symm.toRingHom = g.comp ULift.ringEquiv.symm.toRingHom :=
    Subsingleton.elim _ _
  ext x
  obtain ⟨n⟩ := x
  exact RingHom.congr_fun h n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.natCast_p_eq_zero_quotient (S : Type u) [CommRing S] :
    ((p : ℕ) : S ⧸ Ideal.span {((p : ℕ) : S)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.finiteType_reductionHom (S : Type u) [CommRing S] (hft : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S, f.FiniteType) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.natCast_p_eq_zero_quotient (p := p) S)).FiniteType := by
  obtain ⟨g0, hg0⟩ := hft
  apply RingHom.FiniteType.of_comp_finiteType (f := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.residueHom p)
  have heq : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.natCast_p_eq_zero_quotient (p := p) S)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.residueHom p) =
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)})).comp g0 := by
    apply IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.ringHom_ext_uliftInt _ _
  rw [heq]
  exact hg0.comp_surjective Ideal.Quotient.mk_surjective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilts_exist_on_strict_charts (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsExistOnStrictCharts.{u} p := by
  intro s X χ L γ hχ
  have hdom : IsDomain (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) := hχ.1
  let φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.natCast_p_eq_zero_quotient (p := p) χ.S)
  have hφ : φ.FiniteType := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.finiteType_reductionHom χ.S hχ.2.2.1
  refine ⟨⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S, Spec.map (CommRingCat.ofHom φ), inferInstance, inferInstance, ?_, inferInstance⟩,
    Iso.refl _⟩⟩
  exact HasRingHomProperty.Spec_iff.mpr hφ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsOnStrictCharts
