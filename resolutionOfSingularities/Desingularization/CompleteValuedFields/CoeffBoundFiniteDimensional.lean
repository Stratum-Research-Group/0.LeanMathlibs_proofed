import Desingularization.CompleteValuedFields.PolynomialApprox
namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

theorem exists_one_le_coeff_bound {E : Type*} [NormedField E] {j : ℕ} (f : Fin j → MvPowerSeries (Fin j) E)
    (hf : ∀ i, IsRestricted (f i)) : ∃ M : ℝ, 1 ≤ M ∧ ∀ i I, ‖coeff I (f i)‖ ≤ M := by
  classical
  let S : Fin j → Finset (Fin j →₀ ℕ) := fun i => (hf i 1 one_pos).toFinset
  have hnn : 0 ≤ ∑ i, ∑ I ∈ S i, ‖coeff I (f i)‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + ∑ i, ∑ I ∈ S i, ‖coeff I (f i)‖, ?_, fun i I => ?_⟩
  · linarith
  · by_cases h : I ∈ S i
    · have h1 : ‖coeff I (f i)‖ ≤ ∑ I ∈ S i, ‖coeff I (f i)‖ :=
        Finset.single_le_sum (f := fun I => ‖coeff I (f i)‖) (fun _ _ => norm_nonneg _) h
      have h2 : ∑ I ∈ S i, ‖coeff I (f i)‖ ≤ ∑ i, ∑ I ∈ S i, ‖coeff I (f i)‖ :=
        Finset.single_le_sum (f := fun i => ∑ I ∈ S i, ‖coeff I (f i)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      linarith
    · have : ‖coeff I (f i)‖ < 1 := by
        by_contra hh
        exact h ((Set.Finite.mem_toFinset _).2 (not_lt.1 hh))
      linarith

theorem formalPartialDeriv_sub {R : Type*} [CommRing R] {j : ℕ} (m : Fin j) (F G : MvPowerSeries (Fin j) R) :
    formalPartialDeriv m (F - G) = formalPartialDeriv m F - formalPartialDeriv m G := by
  ext I; simp only [coeff_formalPartialDeriv, map_sub, mul_sub]

theorem isClosed_of_finiteDimensional {E P : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [NormedField P] [IsUltrametricDist P] [NormedAlgebra E P] (K : IntermediateField E P)
    [FiniteDimensional E K] : IsClosed (K : Set P) := by
  by_cases hE : ∀ e : E, e ≠ 0 → ‖e‖ = 1
  · apply isClosed_of_closure_subset
    intro y hy
    have hK1 : ∀ x ∈ K, x ≠ 0 → ‖x‖ = 1 := fun x hx h0 =>
      norm_eq_one_of_isIntegral_of_forall_norm_eq_one hE ((Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : K)).map K.val) h0
    obtain ⟨x1, hx1, hd1⟩ := Metric.mem_closure_iff.1 hy 1 one_pos
    by_contra hyK
    have hpos : 0 < dist y x1 := dist_pos.2 fun h => hyK (h ▸ hx1)
    obtain ⟨x2, hx2, hd2⟩ := Metric.mem_closure_iff.1 hy _ hpos
    have h12 : ‖x1 - x2‖ < 1 := by
      have e : x1 - x2 = (x1 - y) + (y - x2) := by ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [← dist_eq_norm, dist_comm]; exact hd1
      · rw [← dist_eq_norm]; exact hd2.trans hd1
    have heq : x1 = x2 := by
      by_contra hne
      have := hK1 _ (K.sub_mem hx1 hx2) (sub_ne_zero.2 hne)
      linarith
    rw [← heq] at hd2
    exact lt_irrefl _ hd2
  · push_neg at hE
    obtain ⟨e, he0, he1⟩ := hE
    letI : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne ⟨e, he0, he1⟩
    haveI : FiniteDimensional E K.toSubalgebra.toSubmodule := by
      change FiniteDimensional E K; infer_instance
    exact Submodule.closed_of_finiteDimensional K.toSubalgebra.toSubmodule

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
