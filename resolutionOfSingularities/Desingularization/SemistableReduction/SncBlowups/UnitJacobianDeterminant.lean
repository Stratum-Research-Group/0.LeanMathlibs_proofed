import Desingularization.SemistableReduction.SncBlowups.ResidueFieldEquiv
import Desingularization.SemistableReduction.SncBlowups.SubmatrixDeterminant
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isUnit_det_of_isUnitIn_jacobian_det (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {c n : ℕ} (y : Fin n → K)
    (hy : ∀ j, y j ∈ Desingularization.LogRegularModels.nonUnits R) (f : Fin c → K) (a : Fin c → Fin n → R)
    (hf : ∀ i, f i = ∑ j, a i j • y j) (D : Fin c → Derivation k K K)
    (hD : ∀ l, ∀ g ∈ R, D l g ∈ R) (hdet : Desingularization.LogRegularModels.IsUnitIn R (Matrix.of fun i l => D l (f i)).det) :
    ∃ σ : Fin c ↪ Fin n, IsUnit (Matrix.of fun i l => a i (σ l)).det := by
  have : IsLocalRing R := hB.loc_iff.mp hR
  have hfR : ∀ i, f i ∈ R := fun i => by
    rw [hf i]; exact Subalgebra.sum_mem _ fun j _ => R.mul_mem (a i j).2 (hy j).1
  let Mr : Matrix (Fin c) (Fin c) R := Matrix.of fun i l => ⟨D l (f i), hD l _ (hfR i)⟩
  let Er : Matrix (Fin n) (Fin c) R := Matrix.of fun j l => ⟨D l (y j), hD l _ (hy j).1⟩
  let Ar : Matrix (Fin c) (Fin n) R := Matrix.of a
  let ρ := IsLocalRing.residue R
  have hres0 : ∀ j, ρ ⟨y j, (hy j).1⟩ = 0 := fun j => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    exact (hy j).2
  have hM : Mr = Ar * Er + Matrix.of fun i l =>
      ∑ j, (⟨y j, (hy j).1⟩ : R) * ⟨D l (a i j), hD l _ (a i j).2⟩ := by
    ext i l
    simp only [Mr, Er, Ar, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [← Finset.sum_add_distrib]
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum]
    rw [hf i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hmap : Mr.map ρ = Ar.map ρ * Er.map ρ := by
    rw [hM, Matrix.map_add _ (map_add ρ), Matrix.map_mul]
    have : (Matrix.of fun i l => ∑ j, (⟨y j, (hy j).1⟩ : R) * ⟨D l (a i j), hD l _ (a i j).2⟩ :
        Matrix (Fin c) (Fin c) R).map ρ = 0 := by
      ext i l
      simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, hres0, zero_mul, Finset.sum_const_zero,
        Matrix.zero_apply]
    rw [this, add_zero]
  have hdetU : IsUnit Mr.det := by
    rw [← hB.isU_iff]
    have : ((Mr.det : R) : K) = (Matrix.of fun i l => D l (f i)).det := by
      rw [show ((Mr.det : R) : K) = R.val Mr.det from rfl, AlgHom.map_det]
      congr 1
    rw [this]; exact hdet
  have hne : (Ar.map ρ * Er.map ρ).det ≠ 0 := by
    rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hdetU
  obtain ⟨σ, hσ⟩ := exists_submatrix_det_ne_zero_of_mul_det_ne_zero (Ar.map ρ) (Er.map ρ) hne
  refine ⟨σ, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  have hsub : (Matrix.of fun i l => a i (σ l)).map ρ = (Ar.map ρ).submatrix id σ := by ext; rfl
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hsub]
  exact hσ

theorem span_range_extend_eq {R : Subalgebra k K} {c n : ℕ} (σ : Fin c ↪ Fin n) (y : Fin n → K) (f : Fin c → K)
    (a : Fin c → Fin n → R) (hf : ∀ i, f i = ∑ j, a i j • y j)
    (hu : IsUnit (Matrix.of fun i l => a i (σ l)).det) :
    Submodule.span R (Set.range (Function.extend σ f y)) = Submodule.span R (Set.range y) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases h : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := h
      rw [σ.injective.extend_apply, hf i]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Function.extend_apply' _ _ _ h]; exact Submodule.subset_span ⟨j, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    set N := Submodule.span R (Set.range (Function.extend σ f y)) with hN
    have hout : ∀ j, ¬ (∃ i, σ i = j) → y j ∈ N := fun j h => by
      rw [← Function.extend_apply' f y j h]; exact Submodule.subset_span ⟨j, rfl⟩
    have hin : ∀ i, ∑ l, a i (σ l) • y (σ l) ∈ N := fun i => by
      have hfi : f i ∈ N := by
        rw [← σ.injective.extend_apply f y i]; exact Submodule.subset_span ⟨σ i, rfl⟩
      have hsplit : f i = ∑ l, a i (σ l) • y (σ l) + ∑ j ∈ (Finset.univ.map σ)ᶜ, a i j • y j := by
        rw [hf i, ← Finset.sum_add_sum_compl (Finset.univ.map σ), Finset.sum_map]
      have hrest : ∑ j ∈ (Finset.univ.map σ)ᶜ, a i j • y j ∈ N :=
        Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (hout j (by
          rintro ⟨l, rfl⟩; simp at hj))
      have := N.sub_mem hfi hrest
      rwa [hsplit, add_sub_cancel_right] at this
    by_cases h : ∃ l, σ l = j
    · obtain ⟨l, rfl⟩ := h
      exact mem_of_isUnit_det_of_sum_smul_mem N (Matrix.of fun i l => a i (σ l)) hu (fun l => y (σ l))
        (fun i => by simp only [Matrix.of_apply]; exact hin i) l
    · exact hout j h

end Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut
