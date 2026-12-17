import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

namespace MinorsAndDehomogenization
universe u

theorem aeval_div_eq_div_pow_of_isHomogeneous {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n d : ℕ} (P : MvPolynomial (Fin n) Λ)
    (hP : P.IsHomogeneous d) (s : Fin n → K) (t : K) :
    MvPolynomial.aeval (fun j => s j / t) P = MvPolynomial.aeval s P / t ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = d := by
    have := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.degree_eq_weight_one]; exact this
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  congr 2

theorem evalAffineChart_dehomogenize {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {N : ℕ} (s : Fin (N + 1) → K) (a : Fin (N + 1))
    (hs : s a ≠ 0) (P : MvPolynomial (Fin (N + 1)) Λ) :
    evalAffineChart s a (dehomogenize a P) = MvPolynomial.aeval (fun j => s j / s a) P := by
  rw [dehomogenize, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext j
  refine Fin.succAboveCases a ?_ (fun i => ?_) j
  · simp [div_self hs]
  · simp [evalAffineChart]

theorem isUnitIn_mul {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {x y : K}
    (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem coe_mem_spanIn_mul_nonUnitsIn_of_mem_maximalIdeal_sq {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} [IsLocalRing R]
    {x : R} (hx : x ∈ (IsLocalRing.maximalIdeal R) ^ 2) :
    (x : K) ∈ spanIn R {z | ∃ x ∈ nonUnitsIn R, ∃ y ∈ nonUnitsIn R, z = x * y} := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx (fun m hm n hn => ?_) (fun x y hx hy => ?_)
  · have hm' : (m : K) ∈ nonUnitsIn R := ⟨m.2, fun h => hm ((AdjoinInverseChart.isUnitIn_coe_iff m).1 h)⟩
    have hn' : (n : K) ∈ nonUnitsIn R := ⟨n.2, fun h => hn ((AdjoinInverseChart.isUnitIn_coe_iff n).1 h)⟩
    exact Submodule.subset_span ⟨_, hm', _, hn', by push_cast; rfl⟩
  · push_cast
    exact Submodule.add_mem _ hx hy

end MinorsAndDehomogenization

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
