import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.DerivationOfMixedCoordsPBasis

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_localizationAt_of_mem (A : Subalgebra k K) (P : Ideal A) {x : K} (hx : x ∈ A) : x ∈ localizationAt A P :=
  Algebra.subset_adjoin (Or.inl hx)

theorem derivation_mem_localizationAt_of_mem (A : Subalgebra k K) (P : Ideal A) {R : Type*} [CommRing R] [Algebra R K]
    (D : Derivation R K K) (hA : ∀ a ∈ A, D a ∈ A) :
    ∀ x ∈ localizationAt A P, D x ∈ localizationAt A P := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hbP, rfl⟩
    · exact mem_localizationAt_of_mem A P (hA x hx)
    · rw [Derivation.leibniz_inv, smul_eq_mul]
      have hb : (b : K)⁻¹ ∈ localizationAt A P := Algebra.subset_adjoin (Or.inr ⟨b, hbP, rfl⟩)
      exact (localizationAt A P).mul_mem ((localizationAt A P).neg_mem ((localizationAt A P).pow_mem hb 2))
        (mem_localizationAt_of_mem A P (hA b b.2))
  | algebraMap x => exact mem_localizationAt_of_mem A P (hA _ (A.algebraMap_mem x))
  | add x y _ _ hx hy => rw [map_add]; exact (localizationAt A P).add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (localizationAt A P).add_mem ((localizationAt A P).mul_mem hx' hy) ((localizationAt A P).mul_mem hy' hx)

theorem det_mem_of_forall_mem (R : Subalgebra k K) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_apply]
  exact R.sum_mem fun σ _ => Subalgebra.zsmul_mem _ (R.prod_mem fun i _ => hM _ _) _

theorem isUnitIn_det_of_mul_diagonal_mul_eq (R : Subalgebra k K) {n : Type} [Fintype n] [DecidableEq n] (P M : Matrix n n K)
    (w w' : n → K) (hP : ∀ i j, P i j ∈ R) (hM : ∀ i j, M i j ∈ R)
    (h : P * Matrix.diagonal w * M = Matrix.diagonal w') (hw : ∏ i, w i = ∏ i, w' i) (hw0 : ∏ i, w i ≠ 0) :
    IsUnitIn R M.det := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, ← hw] at h1
  have h2 : P.det * M.det = 1 := by
    apply mul_left_cancel₀ hw0
    linear_combination h1
  refine ⟨det_mem_of_forall_mem R M hM, ?_, ?_⟩
  · intro h0
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  · rw [← eq_inv_of_mul_eq_one_left h2]
    exact det_mem_of_forall_mem R P hP

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization
