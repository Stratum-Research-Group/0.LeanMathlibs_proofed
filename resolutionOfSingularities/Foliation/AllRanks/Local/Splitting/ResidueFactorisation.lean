import Foliation.AllRanks.Local.Splitting.SplittingTransport

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting
open Matrix Polynomial

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def IsIntegralBezout (f g : Polynomial Ω) : Prop := ∃ a b : Polynomial Ω, IsIntegralPoly a ∧ IsIntegralPoly b ∧ a * f + b * g = 1

theorem isIntegralPoly_C {c : Ω} (hc : ‖c‖ ≤ 1) : IsIntegralPoly (C c) := fun n => by
  rw [coeff_C]; split_ifs <;> simp [hc]

theorem isIntegralPoly_one : IsIntegralPoly (1 : Polynomial Ω) := by
  rw [← C_1]; exact isIntegralPoly_C (by simp)

theorem isIntegralPoly_zero : IsIntegralPoly (0 : Polynomial Ω) := fun n => by simp

theorem isIntegralPoly_X_sub_C {μ : Ω} (hμ : ‖μ‖ ≤ 1) : IsIntegralPoly (X - C μ) := fun n => by
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs with h1 h2 h2 <;> first | simp [hμ] | omega

theorem isIntegralBezout_comm {f g : Polynomial Ω} (h : IsIntegralBezout f g) : IsIntegralBezout g f := by
  obtain ⟨a, b, ha, hb, e⟩ := h; exact ⟨b, a, hb, ha, by rw [← e]; ring⟩

theorem isIntegralBezout_X_sub_C {μ ν : Ω} (h : ‖μ - ν‖ = 1) : IsIntegralBezout (X - C μ) (X - C ν) := by
  have hne : μ - ν ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h
  refine ⟨C (-(μ - ν)⁻¹), C ((μ - ν)⁻¹), isIntegralPoly_C (by rw [norm_neg, norm_inv, h, inv_one]),
    isIntegralPoly_C (by rw [norm_inv, h, inv_one]), ?_⟩
  have : C (-(μ - ν)⁻¹) * (X - C μ) + C (μ - ν)⁻¹ * (X - C ν) = C ((μ - ν)⁻¹ * (μ - ν)) := by
    simp only [C_neg, C_mul, C_sub]; ring
  rw [this, inv_mul_cancel₀ hne, C_1]

theorem isIntegralBezout_mul_right {f g g' : Polynomial Ω} (hf : IsIntegralPoly f) (hg : IsIntegralPoly g) (hg' : IsIntegralPoly g')
    (h1 : IsIntegralBezout f g) (h2 : IsIntegralBezout f g') : IsIntegralBezout f (g * g') := by
  obtain ⟨a, b, ha, hb, e⟩ := h1
  obtain ⟨a', b', ha', hb', e'⟩ := h2
  refine ⟨a * a' * f + a * b' * g' + a' * b * g, b * b', ?_, isIntegralPoly_mul hb hb', ?_⟩
  · exact isIntegralPoly_add (isIntegralPoly_add (isIntegralPoly_mul (isIntegralPoly_mul ha ha') hf) (isIntegralPoly_mul (isIntegralPoly_mul ha hb') hg'))
      (isIntegralPoly_mul (isIntegralPoly_mul ha' hb) hg)
  · have : (a * f + b * g) * (a' * f + b' * g') = 1 := by rw [e, e', _root_.one_mul]
    rw [← this]; ring

theorem isIntegralBezout_one_right (f : Polynomial Ω) : IsIntegralBezout f 1 := ⟨0, 1, isIntegralPoly_zero, isIntegralPoly_one, by ring⟩

theorem isIntegralPoly_prod_X_sub_C (t : Multiset Ω) (ht : ∀ μ ∈ t, ‖μ‖ ≤ 1) : IsIntegralPoly (t.map fun μ => X - C μ).prod := by
  induction t using Multiset.induction_on with
  | empty => simpa using isIntegralPoly_one
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact isIntegralPoly_mul (isIntegralPoly_X_sub_C (ht a (Multiset.mem_cons_self a t)))
      (ih fun μ hμ => ht μ (Multiset.mem_cons_of_mem hμ))

theorem isIntegralBezout_prod_right {f : Polynomial Ω} (hf : IsIntegralPoly f) (t : Multiset Ω) (ht : ∀ ν ∈ t, ‖ν‖ ≤ 1)
    (hb : ∀ ν ∈ t, IsIntegralBezout f (X - C ν)) : IsIntegralBezout f (t.map fun ν => X - C ν).prod := by
  induction t using Multiset.induction_on with
  | empty => simpa using isIntegralBezout_one_right f
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact isIntegralBezout_mul_right hf (isIntegralPoly_X_sub_C (ht a (Multiset.mem_cons_self a t)))
      (isIntegralPoly_prod_X_sub_C t fun μ hμ => ht μ (Multiset.mem_cons_of_mem hμ)) (hb a (Multiset.mem_cons_self a t))
      (ih (fun μ hμ => ht μ (Multiset.mem_cons_of_mem hμ)) fun μ hμ => hb μ (Multiset.mem_cons_of_mem hμ))

theorem isIntegralBezout_prod_prod (s t : Multiset Ω) (hs : ∀ μ ∈ s, ‖μ‖ ≤ 1) (ht : ∀ ν ∈ t, ‖ν‖ ≤ 1)
    (hst : ∀ μ ∈ s, ∀ ν ∈ t, ‖μ - ν‖ = 1) :
    IsIntegralBezout (s.map fun μ => X - C μ).prod (t.map fun ν => X - C ν).prod := by
  apply isIntegralBezout_prod_right (isIntegralPoly_prod_X_sub_C s hs) t ht
  intro ν hν
  apply isIntegralBezout_comm
  apply isIntegralBezout_prod_right (isIntegralPoly_X_sub_C (ht ν hν)) s hs
  intro μ hμ
  exact isIntegralBezout_X_sub_C (by rw [← norm_neg, neg_sub]; exact hst μ hμ ν hν)

theorem norm_finset_sum_lt {ι : Type*} (s : Finset ι) (f : ι → Ω) {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_le_one_of_isRoot_monic_integral {p : Polynomial Ω} (hm : p.Monic) (hi : IsIntegralPoly p) {μ : Ω} (hμ : p.IsRoot μ) : ‖μ‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hμ0 : 0 < ‖μ‖ := lt_trans zero_lt_one hlt
  set n := p.natDegree with hn
  have he := hμ
  rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, Finset.sum_range_succ, ← hn, hm.coeff_natDegree, _root_.one_mul]
    at he
  have hsmall : ‖∑ i ∈ Finset.range n, p.coeff i * μ ^ i‖ < ‖μ‖ ^ n := by
    refine norm_finset_sum_lt _ _ (pow_pos hμ0 n) fun i hin => ?_
    rw [norm_mul, norm_pow]
    calc ‖p.coeff i‖ * ‖μ‖ ^ i ≤ 1 * ‖μ‖ ^ i := mul_le_mul_of_nonneg_right (hi i) (by positivity)
      _ = ‖μ‖ ^ i := _root_.one_mul _
      _ < ‖μ‖ ^ n := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hin)
  have e : μ ^ n = -∑ i ∈ Finset.range n, p.coeff i * μ ^ i := by linear_combination he
  have : ‖μ‖ ^ n < ‖μ‖ ^ n := by
    calc ‖μ‖ ^ n = ‖μ ^ n‖ := (norm_pow μ n).symm
      _ = ‖∑ i ∈ Finset.range n, p.coeff i * μ ^ i‖ := by rw [e, norm_neg]
      _ < ‖μ‖ ^ n := hsmall
  exact lt_irrefl _ this

theorem one_le_norm_multiset_prod (t : Multiset Ω) (f : Ω → Ω) (h : ∀ x ∈ t, 1 ≤ ‖f x‖) : 1 ≤ ‖(t.map f).prod‖ := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self a t))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem norm_sub_eq_one_of_lt_of_eq {a b : Ω} (ha : ‖a‖ < 1) (hb : ‖b‖ = 1) : ‖a - b‖ = 1 := by
  rw [sub_eq_add_neg]
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a) (y := -b) (by rw [norm_neg, hb]; exact ha.ne)
  rw [this, norm_neg, hb, max_eq_right ha.le]

theorem exists_residue_factorisation [IsAlgClosed Ω] (χ : Polynomial Ω) (hm : χ.Monic) (hi : IsIntegralPoly χ) (lam : Ω) (hlam : χ.IsRoot lam) :
    ∃ P₁ P₂ : Polynomial Ω, P₁.Monic ∧ P₂.Monic ∧ IsIntegralPoly P₁ ∧ IsIntegralPoly P₂ ∧ χ = P₁ * P₂ ∧ IsCoprimeResidue P₁ P₂ ∧
      1 ≤ P₁.natDegree ∧ (∀ θ : Ω, ‖P₁.eval θ‖ < 1 → ‖θ - lam‖ < 1) ∧
      (P₂.natDegree = 0 → ∀ μ ∈ χ.roots, ‖μ - lam‖ < 1) ∧ P₁.eval lam = 0 := by
  classical
  have hcard := IsAlgClosed.card_roots_eq_natDegree (p := χ)
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  set s := χ.roots with hs
  have hne : χ ≠ 0 := hm.ne_zero
  have hint : ∀ μ ∈ s, ‖μ‖ ≤ 1 := fun μ hμ => norm_le_one_of_isRoot_monic_integral hm hi ((Polynomial.mem_roots hne).1 hμ)
  have hlamint : ‖lam‖ ≤ 1 := norm_le_one_of_isRoot_monic_integral hm hi hlam
  set s₁ := s.filter (fun μ => ‖μ - lam‖ < 1) with hs₁
  set s₂ := s.filter (fun μ => ¬ ‖μ - lam‖ < 1) with hs₂
  have hsplit : s₁ + s₂ = s := Multiset.filter_add_not _ _
  refine ⟨(s₁.map fun μ => X - C μ).prod, (s₂.map fun μ => X - C μ).prod,
    monic_multiset_prod_of_monic _ _ fun μ _ => monic_X_sub_C μ,
    monic_multiset_prod_of_monic _ _ fun μ _ => monic_X_sub_C μ,
    isIntegralPoly_prod_X_sub_C _ fun μ hμ => hint μ (Multiset.mem_of_mem_filter hμ),
    isIntegralPoly_prod_X_sub_C _ fun μ hμ => hint μ (Multiset.mem_of_mem_filter hμ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Multiset.prod_add, ← Multiset.map_add, hsplit, hprod]
  · obtain ⟨a, b, ha, hb, e⟩ := isIntegralBezout_prod_prod s₁ s₂ (fun μ hμ => hint μ (Multiset.mem_of_mem_filter hμ))
      (fun μ hμ => hint μ (Multiset.mem_of_mem_filter hμ)) (fun μ hμ ν hν => by
        have h1 := (Multiset.mem_filter.1 hμ).2
        have h2 := (Multiset.mem_filter.1 hν).2
        have hν1 : ‖ν - lam‖ = 1 := le_antisymm
          (le_trans (norm_sub_le_max' _ _) (max_le (hint ν (Multiset.mem_of_mem_filter hν)) hlamint)) (not_lt.1 h2)
        have : μ - ν = (μ - lam) - (ν - lam) := by ring
        rw [this]; exact norm_sub_eq_one_of_lt_of_eq h1 hν1)
    exact ⟨a, b, ha, hb, fun n => by rw [e, sub_self]; simp⟩
  · rw [natDegree_multiset_prod_X_sub_C_eq_card]
    apply Multiset.card_pos_iff_exists_mem.2
    exact ⟨lam, Multiset.mem_filter.2 ⟨(Polynomial.mem_roots hne).2 hlam, by simp⟩⟩
  · intro θ hθ
    by_contra hge
    push Not at hge
    rw [eval_multiset_prod, Multiset.map_map] at hθ
    have := one_le_norm_multiset_prod s₁ ((fun p => Polynomial.eval θ p) ∘ fun μ => X - C μ) (fun μ hμ => by
      have h1 := (Multiset.mem_filter.1 hμ).2
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
      have : θ - μ = (θ - lam) - (μ - lam) := by ring
      rw [this, ← norm_neg, neg_sub]
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := μ - lam) (y := -(θ - lam))
        (by rw [norm_neg]; exact (lt_of_lt_of_le h1 hge).ne)
      rw [sub_eq_add_neg, this, norm_neg, max_eq_right (lt_of_lt_of_le h1 hge).le]
      exact hge)
    exact absurd hθ (not_lt.2 this)
  · intro h0 μ hμ
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_eq_zero] at h0
    have : μ ∈ s₁ := by rw [← add_zero s₁, ← h0, hsplit]; exact hμ
    exact (Multiset.mem_filter.1 this).2
  · rw [eval_multiset_prod]
    apply Multiset.prod_eq_zero
    rw [Multiset.map_map, Multiset.mem_map]
    exact ⟨lam, Multiset.mem_filter.2 ⟨(Polynomial.mem_roots hne).2 hlam, by simp⟩, by simp⟩

end Foliation.AllRanks.Local.Splitting
