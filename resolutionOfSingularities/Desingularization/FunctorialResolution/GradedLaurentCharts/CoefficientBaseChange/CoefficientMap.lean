import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
section
open AddMonoidAlgebra

universe u

variable {K K' : Type u} [Field K] [Field K'] {r : ℕ}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap (φ : K →+* K') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq (φ : K →+* K') (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ f := by
  rw [← coeff_inj]
  ext m
  simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_single (n : Fin r → ℤ) (c : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree
  rw [coeff_single]
  intro x hx
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.component_coefficientMap (φ : K →+* K') (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ f) n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component f n) := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, mapRingHom_single]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_coefficientMap (φ : K →+* K') {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {n : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ f) n := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous f n h, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, mapRingHom_single]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_single n _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.oddAt_coefficientMap (φ : K →+* K') {D : Fin r} {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D f) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ f) :=
  h.elim fun n hn => ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_coefficientMap φ hn.1, hn.2⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap_injective (φ : K →+* K') : Function.Injective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap (r := r) φ) := by
  intro f g h
  rw [← coeff_inj]
  ext m
  have := congrArg (fun x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r => x.coeff m) h
  simp only [coeff_mapRingHom] at this
  exact φ.injective this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_add {f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {n : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f n) (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree g n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f + g) n := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous f n hf, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous g n hg, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, ← single_add]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_single n _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_mul {f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m n : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree g n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f * g) (m + n) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous f m hf, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous g n hg, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, single_mul_single]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_single _ _

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
