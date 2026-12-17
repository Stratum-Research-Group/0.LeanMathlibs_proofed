import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussValueRadiusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundedNonarchAbsValue
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_point_of_algebraMap_mem_gaussPointSupport (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) {f : K}
    (hf : algebraMap K K' f ∈ gaussPointSupport w t ht T hT) : f ∈ w.R := by
  obtain ⟨P, Q, hQ, e⟩ := hf
  rw [eq_div_iff (evalAt_ne_zero_of_gaussNorm_ne_zero w ht hT hQ), evalAt_eq_aeval, evalAt_eq_aeval] at e
  have h0 : aeval T (C f * Q.map w.R.val.toRingHom - P.map w.R.val.toRingHom) = 0 := by
    rw [map_sub, map_mul, aeval_C, e, sub_self]
  have h1 : C f * Q.map w.R.val.toRingHom = P.map w.R.val.toRingHom := by
    by_contra hne
    exact hT ⟨_, sub_ne_zero.2 hne, h0⟩
  have hi : ∃ i, w.v (Q.coeff i : K) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hQ ((gaussNorm_eq_zero_iff w ht Q).2 hn)
  obtain ⟨i, hi⟩ := hi
  have hc := congrArg (fun p => Polynomial.coeff p i) h1
  simp only [coeff_C_mul, coeff_map] at hc
  have hu : IsUnitIn w.R (Q.coeff i : K) := by
    by_contra hn
    exact hi ((w.supp _ (Q.coeff i).2).2 hn)
  have hfe : f = (P.coeff i : K) * (Q.coeff i : K)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hu.2.1]
    exact hc
  rw [hfe]
  exact mul_mem (P.coeff i).2 hu.2.2

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) (h : (1 : K) ∈ spanIn R {m}) : IsUnitIn R m := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have hc' : (c : K) * m = 1 := hc
  have hm0 : m ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hc'
    exact zero_ne_one hc'
  refine ⟨hm, hm0, ?_⟩
  have hinv : m⁻¹ = c := (eq_inv_of_mul_eq_one_left hc').symm
  rw [hinv]
  exact c.2

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
