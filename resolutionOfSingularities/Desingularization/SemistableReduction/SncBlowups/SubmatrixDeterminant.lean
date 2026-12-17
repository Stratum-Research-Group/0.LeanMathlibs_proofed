import Mathlib
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut
universe u v

theorem mem_of_isUnit_det_of_sum_smul_mem {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] (N : Submodule S M) {c : ℕ}
    (P : Matrix (Fin c) (Fin c) S) (hP : IsUnit P.det) (u : Fin c → M)
    (h : ∀ i, ∑ l, P i l • u l ∈ N) (l : Fin c) : u l ∈ N := by
  have key : ∑ i, P.adjugate l i • ∑ m, P i m • u m = P.det • u l := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ m, ∑ i, P.adjugate l i * P i m = (P.adjugate * P) l m := fun m => by
      simp [Matrix.mul_apply]
    simp_rw [← Finset.sum_smul, this, Matrix.adjugate_mul]
    simp [Matrix.smul_apply, Matrix.one_apply, ite_smul]
  have h2 : P.det • u l ∈ N := key ▸ N.sum_mem fun i _ => N.smul_mem _ (h i)
  obtain ⟨w, hw⟩ := hP
  have : u l = (↑w⁻¹ : S) • (P.det • u l) := by
    rw [smul_smul, ← hw, Units.inv_mul, one_smul]
  rw [this]; exact N.smul_mem _ h2

theorem exists_submatrix_det_ne_zero_of_mul_det_ne_zero {F : Type u} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (E : Matrix (Fin n) (Fin m) F) (h : (A * E).det ≠ 0) :
    ∃ σ : Fin m ↪ Fin n, (A.submatrix id σ).det ≠ 0 := by
  let w : Fin n → (Fin m → F) := fun j i => A i j
  have hsp : Submodule.span F (Set.range w) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨E.mulVec ((A * E)⁻¹.mulVec x), ?_⟩
    have hu : IsUnit (A * E).det := isUnit_iff_ne_zero.mpr h
    have : A.mulVec (E.mulVec ((A * E)⁻¹.mulVec x)) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    conv_rhs => rw [← this]
    ext i
    simp [w, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨κ, a, ha, hspa, hli⟩ := exists_linearIndependent' F w
  rw [hsp] at hspa
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let B := Module.Basis.mk hli (by rw [hspa])
  have hcard : Fintype.card κ = m := by
    have := Module.finrank_eq_card_basis B
    simpa using this.symm
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  have : (A.submatrix id (⇑(⟨a ∘ e, ha.comp e.injective⟩ : Fin m ↪ Fin n))).col =
      (w ∘ a) ∘ e := by
    ext l i; simp [w, Matrix.col]
  rw [this]
  exact hli.comp e e.injective

end Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut
