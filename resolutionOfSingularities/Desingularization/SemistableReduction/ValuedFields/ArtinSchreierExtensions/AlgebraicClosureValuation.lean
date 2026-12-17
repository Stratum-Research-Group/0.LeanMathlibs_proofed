import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_extension_algebraicClosure : AlgebraicClosureExtension k Ω w := by
  intro C L a hC hL ha ε hε
  set f := minpoly L a with hf
  set n := f.natDegree with hn
  have hmon : f.Monic := minpoly.monic ha
  set M : ℝ≥0 := max 1 (w a) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMn : 0 < M ^ n := pow_pos (lt_of_lt_of_le one_pos hM1) n
  set δ : ℝ≥0 := ε ^ n / M ^ n with hδdef
  have hδ : 0 < δ := div_pos (pow_pos hε n) hMn
  have hch : ∀ i, ∃ c ∈ C, w (((f.coeff i : L) : Ω) - c) < δ :=
    fun i => hL _ (f.coeff i).2 δ hδ
  choose c hcC hc using hch
  set Q : Polynomial C := X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (⟨c i, hcC i⟩ : C) * X ^ i
    with hQ
  have hdeg : (∑ i ∈ Finset.range n, Polynomial.C (⟨c i, hcC i⟩ : C) * X ^ i).degree < (n : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i hi => ?_)
    exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  have hQm : Q.Monic := monic_X_pow_add hdeg
  have hQn : Q.natDegree = n := by
    rw [hQ, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have : IsAlgClosed C := hC
  have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hQprod : (Q.roots.map fun τ => X - Polynomial.C τ).prod = Q := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rwa [hQm.leadingCoeff, map_one, one_mul] at this
  have hval : w (aeval a Q) = (Q.roots.map fun τ : C => w (a - (τ : Ω))).prod := by
    conv_lhs => rw [← hQprod]
    rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro τ _; simp
  have hfa : aeval a f = 0 := minpoly.aeval L a
  have hfsum : aeval a f = ∑ i ∈ Finset.range n, ((f.coeff i : L) : Ω) * a ^ i + a ^ n := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, ← hn, hmon.coeff_natDegree]
    simp [Algebra.smul_def]
  have hQa : aeval a Q = ∑ i ∈ Finset.range n, (c i - ((f.coeff i : L) : Ω)) * a ^ i := by
    have e : aeval a Q = a ^ n + ∑ i ∈ Finset.range n, c i * a ^ i := by simp [hQ]
    rw [e, Finset.sum_congr rfl (fun i _ => sub_mul (c i) _ (a ^ i)), Finset.sum_sub_distrib]
    rw [hfa] at hfsum
    linear_combination -hfsum
  have hlt : w (aeval a Q) < ε ^ n := by
    rw [hQa]
    refine w.map_sum_lt (pow_pos hε n).ne' fun i hi => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    have hai : w a ^ i ≤ M ^ n :=
      (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
        (pow_le_pow_right₀ hM1 (Finset.mem_range.1 hi).le)
    calc w (((f.coeff i : L) : Ω) - c i) * w a ^ i ≤ w (((f.coeff i : L) : Ω) - c i) * M ^ n := by
          gcongr
      _ < δ * M ^ n := mul_lt_mul_of_pos_right (hc i) hMn
      _ = ε ^ n := div_mul_cancel₀ _ hMn.ne'
  by_contra hno
  have hge : ∀ x ∈ Q.roots.map (fun τ : C => w (a - (τ : Ω))), ε ≤ x := by
    intro x hx
    obtain ⟨τ, -, rfl⟩ := Multiset.mem_map.1 hx
    by_contra h; exact hno ⟨τ, τ.2, not_le.1 h⟩
  have hp := Multiset.pow_card_le_prod hge
  rw [Multiset.card_map, hcard, hQn, ← hval] at hp
  exact absurd hlt (not_lt.2 hp)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure
