import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RelativeFiberNormalForm
open scoped NNReal Topology
open MvPowerSeries Filter Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

lemma exists_retraction (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) :
    ∃ l : Pc →ₗ[specialFiber P w Pc] specialFiber P w Pc, ∀ x : specialFiber P w Pc, l (x : Pc) = x := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (specialFiber P w Pc) Pc)
    (LinearMap.ker_eq_bot.2 (algebraMap (specialFiber P w Pc) Pc).injective)
  exact ⟨g, fun x => by have := LinearMap.congr_fun hg x; exact this⟩

theorem minpoly_coeff_mem_subfield {s : ℕ} (hP : IsClosed (P : Set H)) (hG : GaussLemma P w)
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (Rationality P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    {y : H} (hyA : y ∈ A) (hy1 : ‖y‖ ≤ 1) (hint : IsIntegral Pc y) (i : ℕ) :
    (((minpoly Pc y).coeff i : Pc) : H) ∈ fiberTotal P w := by
  classical
  set ν := minpoly Pc y with hν
  set n := ν.natDegree with hn
  have hmon : ν.Monic := minpoly.monic hint
  let t : Fin (n + 1) → H := fun j => y ^ (j : ℕ)
  have ht : ∀ j, t j ∈ A ∧ ‖t j‖ ≤ 1 := fun j =>
    ⟨A.pow_mem hyA _, by simp only [t, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy1⟩
  let γ : Fin s ⊕ Fin (n + 1) → Pc := Sum.elim (fun _ => 0) (fun j => ν.coeff j)
  have hsum : ∀ c : ℕ → Pc, ∑ j : Fin (n + 1), ((c j : Pc) : H) * t j
      = aeval y (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (c j)) := by
    intro c
    rw [map_sum, ← Finset.sum_range (fun j => ((c j : Pc) : H) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_monomial]; rfl
  have hνsum : ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (ν.coeff j) = ν := by
    conv_rhs => rw [ν.as_sum_range' (n + 1) (Nat.lt_succ_self _)]
  have hγ : ∑ j, ((γ j : Pc) : H) * Sum.elim b t j = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [γ, Sum.elim_inl, Sum.elim_inr, ZeroMemClass.coe_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [hsum (fun j => ν.coeff j), hνsum, hν, minpoly.aeval]
  obtain ⟨l, hl⟩ := exists_retraction P w Pc
  have hlam := relativeCoeff_mem (Sum.elim b t) l γ (relative_span hP hG hnorm hPc hb hTA hctl t ht γ hγ)
  set μ : Pc[X] := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j ((l (ν.coeff j) : Pc)) with hμ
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
    have := hl 1
    rw [OneMemClass.coe_one] at this
    rw [this, OneMemClass.coe_one]
  have hμm : μ.Monic := monic_of_natDegree_le_of_coeff_eq_one n hdeg hlead
  have hdvd : ν ∣ μ := minpoly.dvd Pc y hμ0
  have heq : μ = ν := eq_of_monic_of_dvd_of_natDegree_le hmon hμm hdvd hdeg
  by_cases hi : i < n + 1
  · have h1 : μ.coeff i = ν.coeff i := by rw [heq]
    rw [hcoeff, if_pos hi] at h1
    rw [← h1]
    exact (l (ν.coeff i)).2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact (fiberTotal P w).zero_mem

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
