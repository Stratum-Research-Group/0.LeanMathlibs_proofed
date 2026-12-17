import Desingularization.SemistableReduction.AbhyankarInequality.HenselLemma
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselKrasner
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_pos_le_of_forall_pos (S : Finset Ω) (g : Ω → ℝ≥0) (hg : ∀ a ∈ S, 0 < g a) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r : ℝ≥0, 0 < r ∧ r ≤ ε ∧ ∀ a ∈ S, r ≤ g a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨ε, hε, le_rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨r, hr0, hrε, hr⟩ := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    refine ⟨min r (g a), lt_min hr0 (hg a (Finset.mem_insert_self _ _)),
      (min_le_left _ _).trans hrε, ?_⟩
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hr b hb)

theorem pow_card_le_eval_prod_X_sub_C (c : Ω) (r : ℝ≥0) (s : Multiset Ω) (h : ∀ a ∈ s, r ≤ w (c - a)) :
    r ^ Multiset.card s ≤ w (((s.map fun a => X - C a).prod).eval c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, map_mul, Multiset.card_cons, pow_succ,
      mul_comm]
    simp only [eval_sub, eval_X, eval_C]
    exact mul_le_mul' (h a (Multiset.mem_cons_self _ _))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem exists_monic_coeffs_mem_root_near [IsAlgClosed Ω] (l E : IntermediateField k Ω) (hE : (E : Set Ω) = Desingularization.henselization w l) (c : Ω)
    (hcint : IsIntegral E c) (r : ℝ≥0) (hr : 0 < r) :
    ∃ f₁ : Polynomial Ω, f₁.Monic ∧ f₁.natDegree = (minpoly E c).natDegree ∧ (∀ i, f₁.coeff i ∈ l) ∧
      ∃ c', f₁.eval c' = 0 ∧ w (c - c') < r := by
  classical
  set f := (minpoly E c).map (algebraMap E Ω) with hf
  set n := (minpoly E c).natDegree with hn
  have hfn : f.natDegree = n := natDegree_map _
  have hfm : f.Monic := (minpoly.monic hcint).map _
  have hfc : f.eval c = 0 := by rw [hf, eval_map, ← aeval_def, minpoly.aeval]
  set M := max 1 (w c) ^ n with hMdef
  have hM : 0 < M := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  set η := r ^ n / M with hηdef
  have hη : 0 < η := div_pos (pow_pos hr _) hM
  have hex : ∀ i : ℕ, ∃ b, b ∈ l ∧ w (f.coeff i - b) < η := fun i => by
    have : f.coeff i ∈ Desingularization.henselization w l := by
      rw [← hE, hf, coeff_map]; exact SetLike.coe_mem _
    obtain ⟨b, hb, h⟩ := this.2 η hη
    exact ⟨b, hb, h⟩
  choose b hbl hbw using hex
  set f₁ : Polynomial Ω := X ^ n + ∑ i : Fin n, C (b i) * X ^ (i : ℕ) with hf₁
  have hdeg : degree (∑ i : Fin n, C (b i) * X ^ (i : ℕ)) < n := degree_sum_fin_lt _
  have hm : f₁.Monic := monic_X_pow_add hdeg
  have hnd : f₁.natDegree = n := by
    rw [hf₁, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcoef : ∀ i, f₁.coeff i ∈ l := by
    intro i
    rw [hf₁, coeff_add, coeff_X_pow, finsetSum_coeff]
    refine add_mem (by split_ifs <;> simp) (sum_mem fun j _ => ?_)
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hbl _
    · exact zero_mem _
  have h1 : eval c (X ^ n + ∑ i ∈ Finset.range n, C (f.coeff i) * X ^ i) = 0 := by
    rw [← hfn, ← hfm.as_sum]; exact hfc
  have heval : f₁.eval c = ∑ i : Fin n, (b i - f.coeff i) * c ^ (i : ℕ) := by
    simp only [hf₁, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h1 ⊢
    rw [Finset.sum_range (fun i => f.coeff i * c ^ i)] at h1
    simp only [sub_mul, Finset.sum_sub_distrib]
    linear_combination h1
  have hlt : w (f₁.eval c) < r ^ n := by
    rw [heval]
    refine w.map_sum_lt (pow_pos hr n).ne' fun i _ => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    have hp : w c ^ (i : ℕ) ≤ M :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) i.2.le)
    calc w (f.coeff i - b i) * w c ^ (i : ℕ) ≤ w (f.coeff i - b i) * M := by gcongr
      _ < η * M := mul_lt_mul_of_pos_right (hbw i) hM
      _ = r ^ n := div_mul_cancel₀ _ hM.ne'
  have : ∃ c' ∈ f₁.roots, w (c - c') < r := by
    by_contra hno
    push Not at hno
    have := pow_card_le_eval_prod_X_sub_C c r f₁.roots hno
    rw [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree,
      IsAlgClosed.card_roots_eq_natDegree, hnd] at this
    exact absurd hlt (not_lt.2 this)
  obtain ⟨c', hc', hcw⟩ := this
  exact ⟨f₁, hm, hnd, hcoef, c', ((mem_roots hm.ne_zero).1 hc').eq_zero, hcw⟩

end Desingularization.SemistableReduction.ImmediateExtensions.HenselKrasner
