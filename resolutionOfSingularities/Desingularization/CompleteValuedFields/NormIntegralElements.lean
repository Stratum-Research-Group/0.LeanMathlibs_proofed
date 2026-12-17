import Desingularization.CompleteValuedFields.SeparableZerosDefs

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

section
variable {E P : Type*} [NormedField E] [NormedField P] [IsUltrametricDist P] [NormedAlgebra E P]

theorem norm_eq_one_of_isIntegral_of_forall_norm_eq_one (hE : ∀ e : E, e ≠ 0 → ‖e‖ = 1) {x : P} (hx : IsIntegral E x)
    (h0 : x ≠ 0) : ‖x‖ = 1 := by
  have hc : ∀ i, ‖algebraMap E P ((minpoly E x).coeff i)‖ ≤ 1 := by
    intro i
    rw [norm_algebraMap']
    by_cases h : (minpoly E x).coeff i = 0
    · simp [h]
    · exact (hE _ h).le
  have hm := minpoly.monic hx
  have hr : Polynomial.aeval x (minpoly E x) = 0 := minpoly.aeval E x
  set n := (minpoly E x).natDegree
  have hsum : Polynomial.aeval x (minpoly E x) =
      ∑ i ∈ Finset.range (n + 1), algebraMap E P ((minpoly E x).coeff i) * x ^ i := by
    rw [Polynomial.aeval_eq_sum_range]; simp only [Algebra.smul_def]; rfl
  rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
  · exfalso
    have h0c := minpoly.coeff_zero_ne_zero hx h0
    have hsplit := hsum
    rw [Finset.sum_range_succ', hr] at hsplit
    simp only [pow_zero, mul_one] at hsplit
    have hA : ‖algebraMap E P ((minpoly E x).coeff 0)‖ = 1 := by
      rw [norm_algebraMap']; exact hE _ h0c
    have hB : ‖∑ i ∈ Finset.range n, algebraMap E P ((minpoly E x).coeff (i + 1)) * x ^ (i + 1)‖
        ≤ ‖x‖ := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      intro i _
      rw [norm_mul, norm_pow]
      calc ‖algebraMap E P ((minpoly E x).coeff (i + 1))‖ * ‖x‖ ^ (i + 1) ≤ 1 * ‖x‖ ^ (i + 1) :=
            mul_le_mul_of_nonneg_right (hc _) (by positivity)
        _ ≤ ‖x‖ := by
          rw [one_mul, pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hlt.le)
    have : algebraMap E P ((minpoly E x).coeff 0) =
        -∑ i ∈ Finset.range n, algebraMap E P ((minpoly E x).coeff (i + 1)) * x ^ (i + 1) := by
      linear_combination hsplit.symm
    rw [this, norm_neg] at hA
    linarith
  · exact heq
  · exfalso
    have hsplit := hsum
    rw [Finset.sum_range_succ, hr] at hsplit
    have hlead : (minpoly E x).coeff n = 1 := hm
    rw [hlead, map_one, one_mul] at hsplit
    have hB : ‖∑ i ∈ Finset.range n, algebraMap E P ((minpoly E x).coeff i) * x ^ i‖
        ≤ ‖x‖ ^ (n - 1) := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro i hi
      rw [norm_mul, norm_pow]
      calc ‖algebraMap E P ((minpoly E x).coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i :=
            mul_le_mul_of_nonneg_right (hc _) (by positivity)
        _ ≤ ‖x‖ ^ (n - 1) := by
          rw [one_mul]; exact pow_le_pow_right₀ hgt.le (by simp at hi; omega)
    have hn : 0 < n := minpoly.natDegree_pos hx
    have : x ^ n = -∑ i ∈ Finset.range n, algebraMap E P ((minpoly E x).coeff i) * x ^ i := by
      linear_combination hsplit.symm
    have h2 : ‖x‖ ^ n ≤ ‖x‖ ^ (n - 1) := by rw [← norm_pow, this, norm_neg]; exact hB
    have h3 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ hgt (by omega)
    linarith

end

section
variable {E P : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [NormedField P]
  [IsUltrametricDist P] [NormedAlgebra E P]

theorem norm_eq_of_minpoly_eq {x y : P} (hx : IsIntegral E x) (h : minpoly E x = minpoly E y) :
    ‖x‖ = ‖y‖ := by
  have hy : IsIntegral E y := by
    by_contra hy; exact minpoly.ne_zero hx (h.trans (minpoly.eq_zero hy))
  by_cases hE : ∀ e : E, e ≠ 0 → ‖e‖ = 1
  · by_cases hx0 : x = 0
    · have : y = 0 := by
        have h1 : minpoly E y = Polynomial.X := by rw [← h, hx0, minpoly.zero]
        have := minpoly.aeval E y
        rw [h1, Polynomial.aeval_X] at this; exact this
      rw [hx0, this]
    · have hy0 : y ≠ 0 := by
        intro hy0
        have h1 : minpoly E x = Polynomial.X := by rw [h, hy0, minpoly.zero]
        have := minpoly.aeval E x
        rw [h1, Polynomial.aeval_X] at this; exact hx0 this
      rw [norm_eq_one_of_isIntegral_of_forall_norm_eq_one hE hx hx0, norm_eq_one_of_isIntegral_of_forall_norm_eq_one hE hy hy0]
  · push_neg at hE
    obtain ⟨e, he0, he1⟩ := hE
    letI : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne ⟨e, he0, he1⟩
    let L := algebraicClosure E P
    have key : ∀ z : P, IsIntegral E z → ‖z‖ = spectralValue (minpoly E z) := by
      intro z hz
      have hmem : z ∈ L := (mem_algebraicClosure_iff).2 hz.isAlgebraic
      have h1 : ‖(⟨z, hmem⟩ : L)‖ = spectralNorm E L ⟨z, hmem⟩ :=
        NormedAlgebra.norm_eq_spectralNorm E _
      have h2 : minpoly E (⟨z, hmem⟩ : L) = minpoly E z :=
        (minpoly.algebraMap_eq (algebraMap L P).injective (⟨z, hmem⟩ : L)).symm
      rw [show ‖z‖ = ‖(⟨z, hmem⟩ : L)‖ from rfl, h1, spectralNorm, h2]
    rw [key x hx, key y hy, h]

theorem norm_algHom_apply_of_isIntegral {H : IntermediateField E P} (σ : H →ₐ[E] P) (x : H) (hx : IsIntegral E x) :
    ‖σ x‖ = ‖(x : P)‖ := by
  have hx' : IsIntegral E (x : P) := hx.map (IsScalarTower.toAlgHom E H P)
  symm; apply norm_eq_of_minpoly_eq hx'
  rw [minpoly.algHom_eq σ σ.injective, ← minpoly.algebraMap_eq (algebraMap H P).injective]; rfl

theorem norm_algEquiv_apply_of_isIntegral (g : P ≃ₐ[E] P) {x : P} (hx : IsIntegral E x) : ‖g x‖ = ‖x‖ := by
  symm; apply norm_eq_of_minpoly_eq hx
  rw [minpoly.algEquiv_eq]

end

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P]

theorem norm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h

theorem norm_det_le_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n P)
    (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact norm_prod_le_one _ _ (fun i _ => h _ _)
  · rw [Units.neg_smul, one_smul, norm_neg]; exact norm_prod_le_one _ _ (fun i _ => h _ _)

theorem norm_adjugate_apply_le_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n P)
    (h : ∀ i j, ‖M i j‖ ≤ 1) (i j : n) : ‖M.adjugate i j‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  apply norm_det_le_one
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h _ _

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
