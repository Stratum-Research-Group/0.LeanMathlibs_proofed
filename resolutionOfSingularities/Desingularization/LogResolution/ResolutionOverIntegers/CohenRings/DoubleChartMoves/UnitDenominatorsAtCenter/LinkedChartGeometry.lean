import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BlockMatrices.BlockMatrixDeterminant
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LinkedChartGeometry

open Matrix Desingularization.LogResolution.ExistenceOfResolution.Denominators.BlockMatrices.BlockDeterminants

theorem exists_linkedChartGeometry : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsUnimodularBlockMatrix.{u} := by
  intro m nB N1 n hn eβ R _ r hm hr
  classical
  choose x hxu hxr using hr
  let a0 : Fin m := ⟨0, hm⟩
  let Mι : ∀ a, Matrix (Σ a, Fin (n a)) (Σ a, Fin (n a)) (R a) := fun a i j =>
    if h : i.1 = a then r a j.1 (Fin.cast (congrArg n h) i.2) j.2 else (if j = i then 1 else 0)
  refine ⟨fun c => eβ ⟨a0, Fin.cast (hn a0).symm c⟩,
    fun a => ((Mι a).submatrix (swapBlocks n hn a0 a) id).submatrix eβ.symm eβ.symm, ?_, fun a => ⟨?_, ?_, ?_⟩⟩
  · intro c c' h
    have h' := eβ.injective h
    rw [Sigma.mk.inj_iff] at h'
    have h3 := eq_of_heq h'.2
    exact Fin.ext (by simpa [Fin.ext_iff] using h3)
  · rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute]
    have hM : IsUnit (Mι a).det := by
      refine isUnit_det_of_rows_single_of_block_scalar (Mι a) (fun i => i.1 = a) (x a) (hxu a) ?_ ?_
      · intro i hi j
        simp only [Mι, dif_neg hi]
      · rintro ⟨a1, c⟩ ⟨a2, k⟩ hi hj
        simp only at hi hj
        subst hi; subst hj
        simp only [Mι, dif_pos rfl, hxr, Fin.cast_eq_self, Matrix.smul_apply, one_apply]
        by_cases h : c = k
        · subst h; simp
        · have h' : ¬ (⟨a2, c⟩ : Σ a, Fin (n a)) = ⟨a2, k⟩ :=
            fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
          simp only [h, h', if_false, Matrix.one_apply_ne h, smul_zero]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (swapBlocks n hn a0 a)) with h | h
    · rw [h]; simpa using hM
    · rw [h]; simpa using hM
  · intro c b'
    simp only [submatrix_apply, id, Equiv.symm_apply_apply, swapBlocks_apply_mk_left]
    simp only [Mι, dif_pos rfl]
    rfl
  · intro b hb
    have hi : (swapBlocks n hn a0 a (eβ.symm b)).1 ≠ a := by
      intro h
      apply hb
      rw [swapBlocks_apply_fst, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
      rcases hj : eβ.symm b with ⟨a', c'⟩
      rw [hj] at h
      simp only at h
      subst h
      refine ⟨Fin.cast (hn _) c', ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [← hj, Equiv.apply_symm_apply]
    refine ⟨eβ (swapBlocks n hn a0 a (eβ.symm b)), fun b' => ?_⟩
    simp only [submatrix_apply, id]
    simp only [Mι, dif_neg hi]
    by_cases h : b' = eβ (swapBlocks n hn a0 a (eβ.symm b))
    · rw [if_pos h, if_pos (by rw [h, Equiv.symm_apply_apply])]
    · rw [if_neg h, if_neg (fun e => h (by rw [← e, Equiv.apply_symm_apply]))]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LinkedChartGeometry
