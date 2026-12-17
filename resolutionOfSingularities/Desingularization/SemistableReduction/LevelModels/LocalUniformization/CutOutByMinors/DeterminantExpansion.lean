import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
open scoped BigOperators
open MvPowerSeries Finset
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianFailureLocusIsStable

theorem det_sum_mul_eq_sum_prod_mul_det {S : Type*} [CommRing S] {c n : ℕ} (B : Fin c → Fin n → S) (W : Fin c → Fin n → S) :
    (Matrix.of fun i l => ∑ m, B l m * W i m).det =
      ∑ ψ : Fin c → Fin n, (∏ l, B l (ψ l)) * (Matrix.of fun i l => W i (ψ l)).det := by
  classical
  rw [← Matrix.det_transpose]
  have h : (Matrix.of fun i l => ∑ m, B l m * W i m).transpose = fun l => ∑ m, B l m • (fun i => W i m) := by
    ext l i; simp [Matrix.transpose_apply, Finset.sum_apply, smul_eq_mul]
  rw [h]
  have := (Matrix.detRowAlternating (R := S) (n := Fin c)).toMultilinearMap.map_sum
    (fun l m => B l m • (fun i => W i m))
  simp only [AlternatingMap.coe_multilinearMap] at this
  change Matrix.detRowAlternating _ = _
  rw [this]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [(Matrix.detRowAlternating (R := S) (n := Fin c)).map_smul_univ, smul_eq_mul]
  congr 1
  rw [← Matrix.det_transpose]
  rfl

theorem coeff_det {σ : Type*} [DecidableEq σ] {S : Type*} [CommRing S] {c : ℕ}
    (A : Matrix (Fin c) (Fin c) (MvPowerSeries σ S)) (d : σ →₀ ℕ) :
    coeff d A.det = ∑ e ∈ finsuppAntidiag (univ : Finset (Fin c)) d,
      (Matrix.of fun i l => coeff (e i) (A i l)).det := by
  classical
  have h2 : ∀ e : Fin c →₀ (σ →₀ ℕ), (Matrix.of fun i l => coeff (e i) (A i l)).det =
      ∑ π : Equiv.Perm (Fin c), Equiv.Perm.sign π • ∏ i, coeff (e i) (A i (π i)) := by
    intro e
    rw [← Matrix.det_transpose, Matrix.det_apply]; rfl
  simp_rw [h2]
  rw [← Matrix.det_transpose A, Matrix.det_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Units.smul_def, map_zsmul, coeff_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Units.smul_def]
  rfl

theorem multilinearMap_eq_zero_of_mem_span {F : Type*} [CommRing F] {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : Type*}
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (f : MultilinearMap (RingHom.id F) (fun _ : ι => M) N) (G : Set M) (h0 : ∀ x : ι → M, (∀ i, x i ∈ G) → f x = 0)
    (x : ι → M) (hx : ∀ i, x i ∈ Submodule.span F G) : f x = 0 := by
  suffices H : ∀ s : Finset ι, ∀ x : ι → M, (∀ i, x i ∈ Submodule.span F G) → (∀ i ∉ s, x i ∈ G) → f x = 0 from
    H univ x hx (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x _ h => h0 x fun i => h i (Finset.notMem_empty i)
  | insert a s ha ih =>
    intro x hx hG
    have hker : Submodule.span F G ≤ LinearMap.ker (f.toLinearMap x a) := by
      rw [Submodule.span_le]
      intro g hg
      simp only [SetLike.mem_coe, LinearMap.mem_ker, MultilinearMap.toLinearMap_apply]
      apply ih
      · intro i
        by_cases hi : i = a
        · subst hi; simpa using Submodule.subset_span hg
        · simpa [Function.update_of_ne hi] using hx i
      · intro i hi
        by_cases hia : i = a
        · subst hia; simpa using hg
        · rw [Function.update_of_ne hia]; exact hG i (by simp [hia, hi])
    have := hker (hx a)
    simpa [MultilinearMap.toLinearMap_apply] using this

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianFailureLocusIsStable
