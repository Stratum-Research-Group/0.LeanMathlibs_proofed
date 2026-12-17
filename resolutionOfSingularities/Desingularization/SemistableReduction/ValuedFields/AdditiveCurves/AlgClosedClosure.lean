import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientAlgebraicClosure
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Amalgamation

theorem root_mem_closure {M : Type*} [NormedField M] (C : Subfield M) [hC : IsAlgClosed C]
    (f : M[X]) (hf : f.Monic) (hcoef : ∀ i, f.coeff i ∈ closure (C : Set M)) (a : M)
    (ha : f.eval a = 0) : a ∈ closure (C : Set M) := by
  classical
  rw [Metric.mem_closure_iff]
  intro ε hε
  set n := f.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h
    have : f = 1 := eq_one_of_monic_natDegree_zero hf h
    rw [this, eval_one] at ha; exact one_ne_zero ha
  set Mx : ℝ := max 1 ‖a‖ with hMx
  have hM1 : 1 ≤ Mx := le_max_left _ _
  have hMn : 0 < (n : ℝ) * Mx ^ n :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)) (pow_pos (lt_of_lt_of_le one_pos hM1) n)
  set δ : ℝ := ε ^ n / ((n : ℝ) * Mx ^ n) with hδ
  have hδp : 0 < δ := div_pos (pow_pos hε n) hMn
  have hch : ∀ i, ∃ c ∈ C, dist (f.coeff i) c < δ := fun i =>
    Metric.mem_closure_iff.1 (hcoef i) δ hδp
  choose c hcC hc using hch
  set Q : C[X] := X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (⟨c i, hcC i⟩ : C) * X ^ i with hQ
  have hdeg : (∑ i ∈ Finset.range n, Polynomial.C (⟨c i, hcC i⟩ : C) * X ^ i).degree
      < (n : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i hi => ?_)
    exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  have hQm : Q.Monic := monic_X_pow_add hdeg
  have hQn : Q.natDegree = n := by
    rw [hQ, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hQprod : (Q.roots.map fun τ => X - Polynomial.C τ).prod = Q := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rwa [hQm.leadingCoeff, map_one, one_mul] at this
  have hval : ‖aeval a Q‖₊ = (Q.roots.map fun τ : C => ‖a - (τ : M)‖₊).prod := by
    conv_lhs => rw [← hQprod]
    rw [map_multiset_prod, ← nnnormHom_apply, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro τ _
    simp only [Function.comp, nnnormHom_apply, map_sub, aeval_X, aeval_C]; rfl
  have hfsum : f.eval a = ∑ i ∈ Finset.range n, f.coeff i * a ^ i + a ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, ← hn, hf.coeff_natDegree, one_mul]
  have hQa : aeval a Q = ∑ i ∈ Finset.range n, (c i - f.coeff i) * a ^ i := by
    have e : aeval a Q = a ^ n + ∑ i ∈ Finset.range n, c i * a ^ i := by simp [hQ]; rfl
    rw [e, Finset.sum_congr rfl (fun i _ => sub_mul (c i) _ (a ^ i)), Finset.sum_sub_distrib]
    rw [ha] at hfsum
    linear_combination -hfsum
  have hlt : ‖aeval a Q‖ < ε ^ n := by
    rw [hQa]
    refine (norm_sum_le _ _).trans_lt ?_
    have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 hn0
    refine (Finset.sum_lt_sum_of_nonempty hne (g := fun _ => δ * Mx ^ n) fun i hi => ?_).trans_le ?_
    · rw [norm_mul, norm_pow]
      have hai : ‖a‖ ^ i ≤ Mx ^ n :=
        (pow_le_pow_left₀ (norm_nonneg a) (le_max_right _ _) i).trans
          (pow_le_pow_right₀ hM1 (Finset.mem_range.1 hi).le)
      have hci : ‖c i - f.coeff i‖ < δ := by rw [← dist_eq_norm, dist_comm]; exact hc i
      calc ‖c i - f.coeff i‖ * ‖a‖ ^ i ≤ ‖c i - f.coeff i‖ * Mx ^ n := by gcongr
        _ < δ * Mx ^ n := mul_lt_mul_of_pos_right hci (pow_pos (lt_of_lt_of_le one_pos hM1) n)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
      field_simp
      rfl
  by_contra hno
  push Not at hno
  have hge : ∀ x ∈ Q.roots.map (fun τ : C => ‖a - (τ : M)‖₊), ε.toNNReal ≤ x := by
    intro x hx
    obtain ⟨τ, -, rfl⟩ := Multiset.mem_map.1 hx
    have := hno τ τ.2; rw [dist_eq_norm] at this
    rw [Real.toNNReal_le_iff_le_coe]; exact this
  have hp := Multiset.pow_card_le_prod hge
  rw [Multiset.card_map, hcard, hQn, ← hval] at hp
  have hp' : ε ^ n ≤ ‖aeval a Q‖ := by
    have := NNReal.coe_le_coe.2 hp
    rwa [NNReal.coe_pow, Real.coe_toNNReal _ hε.le, coe_nnnorm] at this
  exact absurd hlt (not_lt.2 hp')

theorem isAlgClosed_closure : algebraicClosure.{u} := by
  intro M _ _ _ C C' hC hC'
  refine IsAlgClosed.of_exists_root C' fun p hmon hirr => ?_
  set f := p.map C'.subtype with hfdef
  have hfm : f.Monic := hmon.map _
  have hdeg : f.degree ≠ 0 := by
    rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hdeg
  have hcoef : ∀ i, f.coeff i ∈ closure (C : Set M) := fun i => by
    rw [← hC', coeff_map]; exact (p.coeff i).2
  have hmem : a ∈ closure (C : Set M) :=
    root_mem_closure C f hfm hcoef a ha
  rw [← hC'] at hmem
  refine ⟨⟨a, hmem⟩, Subtype.val_injective ?_⟩
  have : f.eval a = C'.subtype (p.eval ⟨a, hmem⟩) := by
    rw [hfdef, eval_map, ← eval₂_at_apply]; rfl
  have h0 := ha.eq_zero
  rw [this] at h0
  simpa using h0

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Amalgamation
