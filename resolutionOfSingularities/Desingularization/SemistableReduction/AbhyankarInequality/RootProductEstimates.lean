import Desingularization.SemistableReduction.AbhyankarInequality.HenselizationImmediate
import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosure
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_mul_sub_mul_le {δ : ℝ≥0} (hδ : δ ≤ 1) {x a y b : Ω} (hx : w (x - a) ≤ δ * w x)
    (hy : w (y - b) ≤ δ * w y) : w (x * y - a * b) ≤ δ * w (x * y) := by
  have hb : w b ≤ w y := by
    have e : b = y - (y - b) := by ring
    rw [e]; refine (w.map_sub _ _).trans (max_le le_rfl (hy.trans ?_))
    calc δ * w y ≤ 1 * w y := by gcongr
      _ = w y := one_mul _
  have e : x * y - a * b = x * (y - b) + (x - a) * b := by ring
  rw [e, map_mul w x y]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w x * w (y - b) ≤ w x * (δ * w y) := by gcongr
      _ = δ * (w x * w y) := by ring
  · rw [map_mul]
    calc w (x - a) * w b ≤ (δ * w x) * w y := by gcongr
      _ = δ * (w x * w y) := by ring

theorem valuation_inv_sub_inv_le {δ : ℝ≥0} (hδ : δ < 1) {x a : Ω} (hx : w (x - a) ≤ δ * w x) :
    w (x⁻¹ - a⁻¹) ≤ δ * w x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have h0 : w a = 0 := by simpa using hx
    rw [(Valuation.zero_iff w).1 h0]; simp
  · have hpos : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx0)
    have hlt : w (x - a) < w x := hx.trans_lt (by
      calc δ * w x < 1 * w x := by gcongr
        _ = w x := one_mul _)
    have hwa : w a = w x := w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact hlt)
    have ha0 : a ≠ 0 := by
      intro h; rw [h, map_zero] at hwa; exact hpos.ne' hwa.symm
    have e : x⁻¹ - a⁻¹ = (a - x) * (x⁻¹ * a⁻¹) := by field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_inv₀, w.map_sub_swap, hwa]
    calc w (x - a) * ((w x)⁻¹ * (w x)⁻¹) ≤ (δ * w x) * ((w x)⁻¹ * (w x)⁻¹) := by gcongr
      _ = δ * (w x)⁻¹ := by field_simp

theorem valuation_prod_sub_prod_le {δ : ℝ≥0} (hδ : δ ≤ 1) (x y : Ω) (m : Multiset Ω)
    (h : ∀ τ ∈ m, w (x - y) ≤ δ * w (x - τ)) :
    w ((m.map fun τ => x - τ).prod - (m.map fun τ => y - τ).prod) ≤
      δ * w (m.map fun τ => x - τ).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons τ m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine valuation_mul_sub_mul_le hδ ?_ (ih fun t ht => h t (Multiset.mem_cons_of_mem ht))
    have e : x - τ - (y - τ) = x - y := by ring
    rw [e]; exact h τ (Multiset.mem_cons_self _ _)

theorem exists_lt_le_of_forall_lt (f : Ω → ℝ≥0) (ρ : ℝ≥0) (m : Multiset Ω) (h : ∀ τ ∈ m, ρ < f τ) :
    ∃ s, ρ < s ∧ ∀ τ ∈ m, s ≤ f τ := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨ρ + 1, lt_add_one ρ, by simp⟩
  | cons a m ih =>
    obtain ⟨s, hs, hsm⟩ := ih fun τ hτ => h τ (Multiset.mem_cons_of_mem hτ)
    refine ⟨min (f a) s, lt_min (h a (Multiset.mem_cons_self _ _)) hs, fun τ hτ => ?_⟩
    rcases Multiset.mem_cons.1 hτ with rfl | hτ
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hsm τ hτ)

section
variable (Cf : IntermediateField k Ω) [IsAlgClosed Cf]

theorem aeval_eq_leadingCoeff_mul_prod_roots (T : Ω) (p : Cf[X]) :
    aeval T p = algebraMap Cf Ω p.leadingCoeff *
      ((p.roots.map (algebraMap Cf Ω)).map fun τ => T - τ).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun a _ => by simp

theorem mem_of_mem_map_roots {p : Cf[X]} {τ : Ω} (h : τ ∈ p.roots.map (algebraMap Cf Ω)) : τ ∈ Cf := by
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
  exact a.2

theorem mem_sup_adjoin_induction (T : Ω) (M : Ω → Prop)
    (hC : ∀ c ∈ Cf, M c) (hmul : ∀ a b, M a → M b → M (a * b))
    (hX : ∀ c ∈ Cf, M (T - c)) (hXi : ∀ c ∈ Cf, M (T - c)⁻¹) :
    ∀ x ∈ Cf ⊔ k⟮T⟯, M x := by
  intro x hx
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars, mem_adjoin_simple_iff] at hx
  obtain ⟨r, s, rfl⟩ := hx
  rw [div_eq_mul_inv, aeval_eq_leadingCoeff_mul_prod_roots, aeval_eq_leadingCoeff_mul_prod_roots, mul_inv, ← Multiset.prod_map_inv]
  have h1 : M 1 := by simpa using hC 1 Cf.one_mem
  refine hmul _ _ (hmul _ _ (hC _ (r.leadingCoeff).2) ?_) (hmul _ _ ?_ ?_)
  · refine Multiset.prod_induction _ _ hmul h1 ?_
    intro b hb
    obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.1 hb
    exact hX τ (mem_of_mem_map_roots Cf hτ)
  · rw [← map_inv₀]; exact hC _ (s.leadingCoeff⁻¹).2
  · refine Multiset.prod_induction _ _ hmul h1 ?_
    intro b hb
    obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.1 hb
    exact hXi τ (mem_of_mem_map_roots Cf hτ)

theorem exists_map_eq_of_coeff_mem (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ Cf) :
    ∃ G₀ : Cf[X], G₀.map (algebraMap Cf Ω) = G :=
  (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hG n⟩, rfl⟩)

end

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosure
