import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FrobeniusDeterminant
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P]

variable (P) in
def unitBall : Subring P where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem exists_interpolation {T : Type*} [Fintype T] [DecidableEq T] {N : ℕ} (y : T → Fin N → P)
    (hy : ∀ σ i, ‖y σ i‖ ≤ 1) (hsep : ∀ σ τ, σ ≠ τ → ∃ m, 1 ≤ ‖y σ m - y τ m‖) :
    ∃ r : T → (Fin N →₀ ℕ), 1 ≤ ‖(Matrix.of fun σ τ => ∏ i, y σ i ^ (r τ) i).det‖ := by
  classical
  choose m hm using hsep
  let O := unitBall P
  have hinv : ∀ σ τ (h : σ ≠ τ), ‖(y τ (m σ τ h) - y σ (m σ τ h))⁻¹‖ ≤ 1 := by
    intro σ τ h
    rw [norm_inv, norm_sub_rev]
    exact inv_le_one_of_one_le₀ (hm σ τ h)
  let fac : T → T → MvPolynomial (Fin N) O := fun σ τ =>
    if h : σ = τ then 1 else
      (MvPolynomial.X (m σ τ h) - MvPolynomial.C (⟨y σ (m σ τ h), hy _ _⟩ : O)) *
        MvPolynomial.C (⟨(y τ (m σ τ h) - y σ (m σ τ h))⁻¹, hinv σ τ h⟩ : O)
  let Q : T → MvPolynomial (Fin N) O := fun τ => ∏ σ, fac σ τ
  have hQ : ∀ σ τ, MvPolynomial.eval₂ O.subtype (y σ) (Q τ) = if σ = τ then 1 else 0 := by
    intro σ τ
    simp only [Q, MvPolynomial.eval₂_prod]
    have hfac : ∀ σ', MvPolynomial.eval₂ O.subtype (y σ) (fac σ' τ) =
        if h : σ' = τ then 1 else
          (y σ (m σ' τ h) - y σ' (m σ' τ h)) * (y τ (m σ' τ h) - y σ' (m σ' τ h))⁻¹ := by
      intro σ'
      simp only [fac]
      split_ifs with h
      · simp
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X,
          MvPolynomial.eval₂_C]
    simp only [hfac]
    split_ifs with hst
    · subst hst
      apply Finset.prod_eq_one
      intro σ' _
      split_ifs with h
      · rfl
      · apply mul_inv_cancel₀
        intro h0
        have := hm σ' σ h
        rw [norm_sub_rev, h0, norm_zero] at this
        linarith
    · apply Finset.prod_eq_zero (Finset.mem_univ σ)
      rw [dif_neg hst, sub_self, zero_mul]
  let s : Finset (Fin N →₀ ℕ) := Finset.univ.biUnion fun τ => (Q τ).support
  let A : Matrix T s P := fun σ a => ∏ i, y σ i ^ (a : Fin N →₀ ℕ) i
  let B : Matrix s T P := fun a τ => ((MvPolynomial.coeff (a : Fin N →₀ ℕ) (Q τ) : O) : P)
  have hB : ∀ a τ, ‖B a τ‖ ≤ 1 := fun a τ => (MvPolynomial.coeff (a : Fin N →₀ ℕ) (Q τ)).2
  have hAB : A * B = 1 := by
    ext σ τ
    rw [Matrix.mul_apply, Matrix.one_apply, ← hQ σ τ, MvPolynomial.eval₂_eq']
    change ∑ a : s, (fun a : Fin N →₀ ℕ =>
      (∏ i, y σ i ^ a i) * ((MvPolynomial.coeff a (Q τ) : O) : P)) a = _
    rw [Finset.sum_coe_sort s (fun a : Fin N →₀ ℕ =>
      (∏ i, y σ i ^ a i) * ((MvPolynomial.coeff a (Q τ) : O) : P))]
    have hsub : (Q τ).support ⊆ s := fun a ha =>
      Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _, ha⟩
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · intro a _ ha
      rw [MvPolynomial.notMem_support_iff] at ha
      simp [ha]
  obtain ⟨r, hr⟩ := exists_isUnit_minor A B hB hAB
  exact ⟨fun τ => (r τ : Fin N →₀ ℕ), hr⟩

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton
