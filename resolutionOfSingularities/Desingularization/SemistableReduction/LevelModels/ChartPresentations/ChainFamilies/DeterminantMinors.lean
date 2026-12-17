import Desingularization.SemistableReduction.LevelModels.StableIdeals.UnitMinor
namespace Desingularization.SemistableReduction.LevelSubrings

universe u

theorem exists_isUnit_det_submatrix_of_isUnit_det_mul {R : Type*} [CommRing R] [IsLocalRing R] {ι N : Type*} [Fintype ι] [DecidableEq ι] [Fintype N]
    [DecidableEq N] (D : Matrix ι N R) (J : Matrix N ι R) (h : IsUnit (D * J).det) :
    ∃ sr : ι → N, IsUnit (Matrix.of fun i l => J (sr i) l).det := by
  have hT : IsUnit ((D * J).transpose).det := by rwa [Matrix.det_transpose]
  have h1 : J.transpose * (D.transpose * ((D * J).transpose)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hT]
  obtain ⟨sr, hsr⟩ := UnitDeterminants.exists_isUnit_det_submatrix_of_mul_eq_one J.transpose _ h1
  refine ⟨sr, ?_⟩
  rw [← Matrix.det_transpose]
  exact hsr

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals in
theorem exists_isUnitIn_det_rows_of_isUnitIn_det_sum {kk K : Type u} [Field kk] [Field K] [Algebra kk K] (hBase : SubalgebraSpectrumProperties kk) {R : Subalgebra kk K} (hL : IsLocalSubalgebra R)
    {ι N σ : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N] (D : ι → N → K) (J : N → σ → K)
    (hD : ∀ i n, D i n ∈ R) (hJ : ∀ n j, J n j ∈ R) (a : ι → σ)
    (h : Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => ∑ n, D i n * J n (a l)))) :
    ∃ sr : ι → N, Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => J (sr i) (a l))) := by
  have := hBase.loc_iff.mp hL
  let D' : Matrix ι N R := Matrix.of fun i n => ⟨D i n, hD i n⟩
  let J' : Matrix N ι R := Matrix.of fun n l => ⟨J n (a l), hJ n (a l)⟩
  have hdet : ((D' * J').det : K) = Matrix.det (Matrix.of fun i l => ∑ n, D i n * J n (a l)) := by
    rw [show ((D' * J').det : K) = R.val.toRingHom (D' * J').det from rfl, RingHom.map_det]
    congr 1
    ext i l
    simp [Matrix.mul_apply, D', J']
  have hu : IsUnit (D' * J').det := (hBase.isU_iff _).mp (by rw [hdet]; exact h)
  obtain ⟨sr, hsr⟩ := exists_isUnit_det_submatrix_of_isUnit_det_mul D' J' hu
  refine ⟨sr, ?_⟩
  have h1 := (hBase.isU_iff _).mpr hsr
  convert h1 using 1
  rw [show ((Matrix.of fun i l => J' (sr i) l).det : K) = R.val.toRingHom (Matrix.of fun i l => J' (sr i) l).det from rfl,
    RingHom.map_det]
  rfl

end Desingularization.SemistableReduction.LevelSubrings
