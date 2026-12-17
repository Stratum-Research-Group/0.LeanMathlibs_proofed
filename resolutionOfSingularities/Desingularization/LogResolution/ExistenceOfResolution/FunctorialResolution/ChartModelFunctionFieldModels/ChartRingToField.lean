import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ProperBirationalModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ChartRingToField
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.quotientChartEquiv_bijective (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) : Function.Bijective R.quotientBoundaryMap := by
  let inv : R.doubleChart.S ⧸ Ideal.span {R.doubleChart.C.equation p} →+* χ.S ⧸ Ideal.span {χ.C.equation p} :=
    Ideal.quotientMap _ R.ringEquiv.symm.toRingHom (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      show R.ringEquiv.symm (R.doubleChart.C.equation p) ∈ _
      rw [← R.equiv_map_boundary, RingEquiv.symm_apply_apply]
      exact Ideal.subset_span rfl)
  have h1 : ∀ x, inv (R.quotientBoundaryMap x) = x := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientBoundaryMap, Ideal.quotientMap_mk]
  have h2 : ∀ y, R.quotientBoundaryMap (inv y) = y := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp [inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientBoundaryMap, Ideal.quotientMap_mk]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.quotientModPChartEquiv_bijective (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) : Function.Bijective R.quotientPrimeMap := by
  let inv : R.doubleChart.S ⧸ Ideal.span {((p : ℕ) : R.doubleChart.S)} →+* χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)} :=
    Ideal.quotientMap _ R.ringEquiv.symm.toRingHom (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      show R.ringEquiv.symm ((p : ℕ) : R.doubleChart.S) ∈ _
      rw [map_natCast]
      exact Ideal.subset_span rfl)
  have h1 : ∀ x, inv (R.quotientPrimeMap x) = x := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientPrimeMap, Ideal.quotientMap_mk]
  have h2 : ∀ y, R.quotientPrimeMap (inv y) = y := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp [inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientPrimeMap, Ideal.quotientMap_mk]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

end

section
variable {k K A B : Type u} [CommRing k] [Field K] [Algebra k K] [CommRing A] [CommRing B]
  (Rs : Subalgebra k K) (ι : Rs →+* A) (hι : Function.Bijective ι) (sg : B →+* A)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField : B →+* K :=
  Rs.val.toRingHom.comp ((RingEquiv.ofBijective ι hι).symm.toRingHom.comp sg)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_injective (hsg : Function.Bijective sg) : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField Rs ι hι sg) :=
  Subtype.val_injective.comp ((RingEquiv.ofBijective ι hι).symm.injective.comp hsg.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_eq_of_eq (a : Rs) (x : B) (h : ι a = sg x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField Rs ι hι sg x = (a : K) := by
  show (((RingEquiv.ofBijective ι hι).symm (sg x) : Rs) : K) = a
  rw [← h]
  congr 1
  exact (RingEquiv.ofBijective ι hι).symm_apply_apply a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_fractions (hsg : Function.Bijective sg) (hch : ∀ x : K, ∃ a ∈ Rs, ∃ b ∈ Rs, b ≠ 0 ∧ x = a / b) :
    ∀ x : K, ∃ a b : B, x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField Rs ι hι sg a / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField Rs ι hι sg b := by
  intro x
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hch x
  obtain ⟨a', ha'⟩ := hsg.2 (ι ⟨a, ha⟩)
  obtain ⟨b', hb'⟩ := hsg.2 (ι ⟨b, hb⟩)
  refine ⟨a', b', ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_eq_of_eq Rs ι hι sg ⟨a, ha⟩ a' ha'.symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_eq_of_eq Rs ι hι sg ⟨b, hb⟩ b' hb'.symm]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ChartRingToField
