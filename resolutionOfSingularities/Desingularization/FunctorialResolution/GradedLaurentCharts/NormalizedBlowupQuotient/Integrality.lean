import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.Integrality
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_of_mem {B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ B) : IsIntegral B y :=
  isIntegral_algebraMap (R := B) (x := (⟨y, hy⟩ : B))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_mono {A B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : A ≤ B) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : IsIntegral A x) :
    IsIntegral B x := by
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h), hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_sq_add_mul {B A : Type*} [CommRing A] [CommRing B] [Algebra B A] {a b t : A}
    (ha : IsIntegral B (a ^ 2 * t)) (hb : IsIntegral B (b ^ 2 * t)) : IsIntegral B ((a + b) ^ 2 * t) := by
  have hab : IsIntegral B (a * b * t) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have e : (a * b * t) ^ 2 = (a ^ 2 * t) * (b ^ 2 * t) := by ring
    rw [e]
    exact ha.mul hb
  have e : (a + b) ^ 2 * t = a ^ 2 * t + b ^ 2 * t + (a * b * t + a * b * t) := by ring
  rw [e]
  exact (ha.add hb).add (hab.add hab)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_sq_sum_mul {B A : Type*} [CommRing A] [CommRing B] [Algebra B A] {ι : Type*} (s : Finset ι)
    (f : ι → A) (t : A) (h : ∀ i ∈ s, IsIntegral B (f i ^ 2 * t)) : IsIntegral B ((∑ i ∈ s, f i) ^ 2 * t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isIntegral_zero : IsIntegral B (0 : A))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_sq_add_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.component_mul (x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x * y) n = ∑ m ∈ x.coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component y (n - m) := by
  rw [show x * y = ∑ m ∈ x.coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x m * y by rw [← Finset.sum_mul, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ _ m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component x m), mul_comm]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.isIntegral_of_component_zero (A B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x 0) (hx : IsIntegral A x)
    (hB : ∀ s ∈ A, IsIntegral B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component s 0)) : IsIntegral B x := by
  obtain ⟨p, hpm, hp⟩ := hx
  set N := p.natDegree
  let C := integralClosure B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
  let f : Fin N → C := fun j =>
    ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((p.coeff j : A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) 0, (mem_integralClosure_iff _ _).2 (hB _ (p.coeff j).2)⟩
  have hxe : x = single 0 (x.coeff 0) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous x 0 hx0
  have hpow : ∀ j : ℕ, x ^ j = single 0 (x.coeff 0 ^ j) := by
    intro j
    rw [hxe, single_pow, smul_zero]
    simp
  have hcx : ∀ (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (j : ℕ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (b * x ^ j) 0 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component b 0 * x ^ j := by
    intro b j
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous b (x ^ j) 0 (by rw [hpow]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single _ _), sub_zero]
  have hxN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x ^ N) 0 = x ^ N := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.component_homogeneous (by rw [hpow]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single _ _) 0, if_pos rfl]
  have hsum : x ^ N + ∑ j : Fin N, ((p.coeff j : A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ^ (j : ℕ) = 0 := by
    have h := hp
    rw [hpm.as_sum] at h
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Finset.sum_range] using h
  have hsum0 : x ^ N + ∑ j : Fin N, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((p.coeff j : A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) 0 * x ^ (j : ℕ) = 0 := by
    have h := congrArg (fun z => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component z 0) hsum
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum, hcx, hxN, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero] at h
    exact h
  have hC : IsIntegral C x := by
    refine ⟨Polynomial.X ^ N + ∑ j : Fin N, Polynomial.C (f j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    exact hsum0
  exact isIntegral_trans x hC

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.Integrality
