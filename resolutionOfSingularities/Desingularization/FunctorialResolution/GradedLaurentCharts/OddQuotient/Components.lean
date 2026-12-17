import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
universe u

section

open AddMonoidAlgebra

variable {K : Type u} [Field K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component (n : Fin r → ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single n (f.coeff n)

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection (D : Fin r) (c : ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := ofCoeff (f.coeff.filter (fun n => n D = c))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection (D : Fin r) (c : ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f).coeff n = if n D = c then f.coeff n else 0 := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection, Finsupp.filter_apply]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_add (D : Fin r) (c : ℤ) (f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (f + g) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f + _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c g := by
  ext n; simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection, coeff_add, Finsupp.add_apply]; split_ifs <;> simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero (D : Fin r) (c : ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0 := by
  ext n; simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_sum (D : Fin r) (c : ℤ) {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (∑ i ∈ s, f i) = ∑ i ∈ s, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_add, ih]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : ∑ n ∈ f.coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n f = f := by
  conv_rhs => rw [← sum_coeff_single f]
  rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_directionProjection (D : Fin r) (c : ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f) = if n D = c then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n f else 0 := by
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection]; split_ifs <;> simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_single (D : Fin r) (c : ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m : Fin r → ℤ) (a : K) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (f * single m a) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D (c - m D) f * single m a := by
  ext q
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection, coeff_mul_single_apply, Pi.add_apply, Pi.neg_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega) | simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single (m : Fin r → ℤ) (a : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single m a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m := by
  intro n hn
  simp only [coeff_single, Finset.mem_coe] at hn
  have := Finsupp.support_single_subset hn
  simpa using this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m ↔ f = single m (f.coeff m) := by
  constructor
  · intro h; ext n
    by_cases hn : n = m
    · subst hn; simp
    · have : n ∉ f.coeff.support := fun hs => hn (by simpa using h hs)
      rw [Finsupp.notMem_support_iff] at this
      simp [coeff_single, Ne.symm hn, this]
  · intro h; rw [h]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul {f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m m' : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree g m') :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f * g) (m + m') := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff] at hf hg
  rw [hf, hg, single_mul_single]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_zero (m : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m := by
  intro n hn; simp at hn

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component (n : Fin r → ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n f) n := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_homogeneous (D : Fin r) (c : ℤ) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f = if m D = c then f else 0 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff] at hf
  rw [hf]; generalize f.coeff m = a
  split_ifs with h3
  · ext n; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection]
    split_ifs with h1
    · rfl
    · rw [coeff_single, Finsupp.single_apply, if_neg]; rintro rfl; exact h1 h3
  · ext n; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection]
    split_ifs with h1
    · rw [coeff_single, Finsupp.single_apply, if_neg]
      · simp
      · rintro rfl; exact h3 h1
    · simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous (q : Fin r → ℤ) (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree h m) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component q (b * h) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component (q - m) b * h := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff] at hh
  rw [hh, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_mul_single_apply, single_mul_single, sub_add_cancel, sub_eq_add_neg]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_homogeneous (D : Fin r) (c : ℤ) (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree h m) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (b * h) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D (c - m D) b * h := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff] at hh
  rw [hh, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_single]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
