import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
universe u

theorem aeval_const_mul_of_isHomogeneous {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n d : ℕ} {P : MvPolynomial (Fin n) Λ}
    (hP : P.IsHomogeneous d) (c : K) (x : Fin n → K) :
    MvPolynomial.aeval (fun i => c * x i) P = c ^ d * MvPolynomial.aeval x P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hP (MvPolynomial.mem_support_iff.mp hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i ∈ m.support, m i = d := by
    rw [← hd]; simp [Finsupp.weight_apply, Finsupp.sum]
  rw [this]; ring

theorem aeval_mem_of_forall_mem {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n : ℕ} (R : Subalgebra Λ K) (x : Fin n → K)
    (hx : ∀ i, x i ∈ R) (P : MvPolynomial (Fin n) Λ) : MvPolynomial.aeval x P ∈ R := by
  have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := Λ) (fun i => (⟨x i, hx i⟩ : R)) R.val) P
  simp only [AlgHom.comp_apply] at h
  have e : (fun i => R.val (⟨x i, hx i⟩ : R)) = x := rfl
  rw [e] at h
  rw [← h]; exact (MvPolynomial.aeval (fun i => (⟨x i, hx i⟩ : R)) P).2

theorem aeval_div_pow_eq_aeval_div {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n d : ℕ} {P : MvPolynomial (Fin n) Λ}
    (hP : P.IsHomogeneous d) (s : Fin n → K) (c : Fin n) :
    MvPolynomial.aeval s P / s c ^ d = MvPolynomial.aeval (fun i => s i / s c) P := by
  have := aeval_const_mul_of_isHomogeneous hP (s c)⁻¹ s
  simp only [div_eq_mul_inv] at *
  rw [show (fun i => s i * (s c)⁻¹) = fun i => (s c)⁻¹ * s i from funext fun i => mul_comm _ _, this, inv_pow]
  ring

theorem aeval_div_pow_mem_of_forall_div_mem {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n d : ℕ} {P : MvPolynomial (Fin n) Λ}
    (hP : P.IsHomogeneous d) (s : Fin n → K) (c : Fin n) (R : Subalgebra Λ K) (h : ∀ b, s b / s c ∈ R) :
    MvPolynomial.aeval s P / s c ^ d ∈ R := by
  rw [aeval_div_pow_eq_aeval_div hP]; exact aeval_mem_of_forall_mem R _ h P

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
