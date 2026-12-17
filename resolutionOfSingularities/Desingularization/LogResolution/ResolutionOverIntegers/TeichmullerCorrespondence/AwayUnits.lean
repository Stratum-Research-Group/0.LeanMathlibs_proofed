import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.EvalContinuityOfCoeffsBounded
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

section
variable {Λ Kh : Type u} [CommRing Λ] [Field Kh] [Algebra Λ Kh]

theorem isUnitIn_mul {R : Subalgebra Λ Kh} {x y : Kh} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_pow {R : Subalgebra Λ Kh} {x : Kh} (hx : IsUnitIn R x) : ∀ k : ℕ, IsUnitIn R (x ^ k)
  | 0 => ⟨by rw [pow_zero]; exact R.one_mem, by simp, by simp [R.one_mem]⟩
  | k + 1 => by rw [pow_succ]; exact isUnitIn_mul (isUnitIn_pow hx k) hx

theorem toFun_eq_one_of_isUnitIn {w : LocalSeminorm Λ Kh} {R : Subalgebra Λ Kh} (hc : w.IsCentredAt R) {x : Kh} (hx : IsUnitIn R x) : w.v x = 1 := by
  obtain ⟨h1, h2⟩ := hc.2 x hx.1
  exact le_antisymm h1 (not_lt.mp fun h => (h2.mp h) hx)
end

variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ Kh]

theorem adjoinCoords_le_away (A : Subalgebra Λ K) {n : ℕ} (z : Fin n → Kh) (D : Kh) : adjoinCoords A z ≤ away (adjoinCoords A z) D :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (B : Subalgebra Λ Kh) (D : Kh) : D⁻¹ ∈ away B D := Algebra.subset_adjoin (Or.inr rfl)

theorem isUnitIn_of_mem_spec_away (hB : ChartAxioms Λ) {B : Subalgebra Λ Kh} {D : Kh} (hD : D ∈ B) (hD0 : D ≠ 0) {R' : Subalgebra Λ Kh}
    (hR' : R' ∈ spec (away B D)) : IsUnitIn R' D := by
  have hle : away B D ≤ R' := ((hB.spec_iff (A := away B D) (R := R')).mp hR').2.1
  exact ⟨hle (Algebra.subset_adjoin (Or.inl hD)), hD0, hle (inv_mem_away B D)⟩

theorem exists_mvPolynomialEvalCoords_mul_eq_of_mem_spec_away (hB : ChartAxioms Λ) (A : Subalgebra Λ K) {n : ℕ} (z : Fin n → Kh) {D : Kh} (hD : D ∈ adjoinCoords A z)
    (hD0 : D ≠ 0) {R' : Subalgebra Λ Kh} (hR' : R' ∈ spec (away (adjoinCoords A z) D)) {f : Kh} (hf : f ∈ R') :
    ∃ mb mc : MvPolynomial (Fin n) A, mvPolynomialEvalCoords A z mb = f * mvPolynomialEvalCoords A z mc ∧ IsUnitIn R' (mvPolynomialEvalCoords A z mc) := by
  obtain ⟨-, -, hfrac⟩ := (hB.spec_iff (A := away (adjoinCoords A z) D) (R := R')).mp hR'
  obtain ⟨b, hb, c, hc, hcu, rfl⟩ := hfrac f hf
  obtain ⟨k1, hk1⟩ := (hB.mem_away (A := adjoinCoords A z) hD hD0).mp hb
  obtain ⟨k2, hk2⟩ := (hB.mem_away (A := adjoinCoords A z) hD hD0).mp hc
  have hB' : D ^ k2 * (D ^ k1 * b) ∈ adjoinCoords A z := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hD _) hk1
  have hC' : D ^ k1 * (D ^ k2 * c) ∈ adjoinCoords A z := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hD _) hk2
  obtain ⟨mb, hmb⟩ := exists_mvPolynomialEvalCoords_eq_of_mem A z hB'
  obtain ⟨mc, hmc⟩ := exists_mvPolynomialEvalCoords_eq_of_mem A z hC'
  refine ⟨mb, mc, ?_, ?_⟩
  · rw [hmb, hmc]; field_simp [hcu.2.1]
  · rw [hmc]
    exact isUnitIn_mul (isUnitIn_pow (isUnitIn_of_mem_spec_away hB hD hD0 hR') _) (isUnitIn_mul (isUnitIn_pow (isUnitIn_of_mem_spec_away hB hD hD0 hR') _) hcu)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
