import Desingularization.LogResolution.PurelyInseparableApproximation.TateFractionRelations
open scoped NNReal Topology
open MvPowerSeries Filter Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

lemma exists_retraction_tateFractionFieldInClosure (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) :
    ∃ l : Pc →ₗ[tateFractionFieldInClosure P w Pc] tateFractionFieldInClosure P w Pc, ∀ x : tateFractionFieldInClosure P w Pc, l (x : Pc) = x := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (tateFractionFieldInClosure P w Pc) Pc)
    (LinearMap.ker_eq_bot.2 (algebraMap (tateFractionFieldInClosure P w Pc) Pc).injective)
  refine ⟨g, fun x => ?_⟩
  have hx := LinearMap.congr_fun hg x
  exact hx

theorem minpoly_coeff_mem_tateFractionField {s : ℕ} (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w)
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    {y : H} (hyA : y ∈ A) (hy1 : ‖y‖ ≤ 1) (hint : IsIntegral Pc y) (i : ℕ) :
    (((minpoly Pc y).coeff i : Pc) : H) ∈ tateFractionField P w := by
  classical
  set ν := minpoly Pc y with hν
  set n := ν.natDegree with hn
  have hmon : ν.Monic := minpoly.monic hint
  let t : Fin (n + 1) → H := fun j => y ^ (j : ℕ)
  have ht : ∀ j, t j ∈ A ∧ ‖t j‖ ≤ 1 := fun j =>
    ⟨A.pow_mem hyA _, by simp only [t, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy1⟩
  let γ : Fin s ⊕ Fin (n + 1) → Pc := Sum.elim (fun _ => 0) (fun j => ν.coeff j)
  have hsum : ∀ c : ℕ → Pc, ∑ j : Fin (n + 1), ((c j : Pc) : H) * t j
      = aeval y (∑ j ∈ Finset.range (n + 1), monomial j (c j)) := by
    intro c
    rw [map_sum, ← Finset.sum_range (fun j => ((c j : Pc) : H) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_monomial]; rfl
  have hνsum : ∑ j ∈ Finset.range (n + 1), monomial j (ν.coeff j) = ν := by
    conv_rhs => rw [ν.as_sum_range' (n + 1) (Nat.lt_succ_self _)]
  have hγ : ∑ j, ((γ j : Pc) : H) * Sum.elim b t j = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [γ, Sum.elim_inl, Sum.elim_inr, ZeroMemClass.coe_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [hsum (fun j => ν.coeff j), hνsum, hν, minpoly.aeval]
  obtain ⟨l, hl⟩ := exists_retraction_tateFractionFieldInClosure P w Pc
  have hlam := sum_retraction_mul_eq_zero_of_mem_span_fractionRelations (Sum.elim b t) l γ (mem_span_fractionRelations_of_sum_mul_eq_zero hP hG hnorm hPc hb hTA hctl t ht γ hγ)
  set μ : Pc[X] := ∑ j ∈ Finset.range (n + 1), monomial j ((l (ν.coeff j) : Pc)) with hμ
  have hμ0 : aeval y μ = 0 := by
    rw [hμ, ← hsum (fun j => (l (ν.coeff j) : Pc)), ← hlam, Fintype.sum_sum_type]
    simp only [γ, Sum.elim_inl, Sum.elim_inr, map_zero, ZeroMemClass.coe_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
  have hcoeff : ∀ k, μ.coeff k = if k < n + 1 then (l (ν.coeff k) : Pc) else 0 := by
    intro k
    rw [hμ, finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp only [Finset.mem_range]
  have hdeg : μ.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff, if_neg (by push_cast at hk ⊢; omega)]
  have hlead : μ.coeff n = 1 := by
    rw [hcoeff, if_pos (Nat.lt_succ_self _)]
    have h1 : ν.coeff n = 1 := hmon
    rw [h1]
    have h2 := hl 1
    rw [OneMemClass.coe_one] at h2
    rw [h2, OneMemClass.coe_one]
  have hμm : μ.Monic := monic_of_natDegree_le_of_coeff_eq_one n hdeg hlead
  have hdvd : ν ∣ μ := minpoly.dvd Pc y hμ0
  have heq : μ = ν := eq_of_monic_of_dvd_of_natDegree_le hmon hμm hdvd hdeg
  by_cases hi : i < n + 1
  · have h1 : μ.coeff i = ν.coeff i := by rw [heq]
    rw [hcoeff, if_pos hi] at h1
    rw [← h1]
    exact (l (ν.coeff i)).2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact (tateFractionField P w).zero_mem

end Desingularization.LogResolution.DeckTransformations.TateFractionField
