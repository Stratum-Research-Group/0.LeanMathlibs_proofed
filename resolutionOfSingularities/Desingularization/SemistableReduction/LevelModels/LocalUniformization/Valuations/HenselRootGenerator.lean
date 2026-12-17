import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselRootSubalgebra
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationPrimitiveElement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem exists_pos_forall_le (T : Finset Ω) (g : Ω → ℝ≥0) (h : ∀ x ∈ T, 0 < g x) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ x ∈ T, ε ≤ g x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert x T hx ih =>
    obtain ⟨ε, hε, hT⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨min ε (g x), lt_min hε (h x (Finset.mem_insert_self _ _)), ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hT y hy)

theorem valuation_pos {x : Ω} (hx : x ≠ 0) : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)

theorem exists_generator_valuation_one_other_roots_lt_one (hB : HenselizationIsImmediateField k Ω w) (F : IntermediateField k Ω) (c : Ω) (hc : c ∈ henselization w F)
    (hcF : c ∉ F) : ∃ Z ∈ henselization w F, w Z = 1 ∧
      (∀ r ∈ ((minpoly F Z).map (algebraMap F Ω)).roots, r ≠ Z → w r < 1) ∧ c ∈ F ⊔ k⟮Z⟯ := by
  classical
  obtain ⟨⟨E, hE⟩, hFE, -, -⟩ := hB F
  have hcE : c ∈ E := by rw [← SetLike.mem_coe, hE]; exact hc
  have hFE' : ∀ x ∈ F, x ∈ E := fun x hx => by rw [← SetLike.mem_coe, hE]; exact hFE hx
  have hint : IsIntegral F c := hc.1.isIntegral
  have hf0 : (minpoly F c).map (algebraMap F Ω) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  obtain ⟨ε, hε, hεT⟩ := exists_pos_forall_le (((minpoly F c).map (algebraMap F Ω)).roots.toFinset.erase c)
    (fun ψ => w (c - ψ)) (fun ψ hψ => valuation_pos (sub_ne_zero.2 (Ne.symm (Finset.mem_erase.1 hψ).1)))
  obtain ⟨τ, hτF, hτ⟩ := hc.2 ε hε
  have hcτ : c - τ ≠ 0 := sub_ne_zero.2 (fun h => hcF (h ▸ hτF))
  have hwcτ : 0 < w (c - τ) := valuation_pos hcτ
  obtain ⟨τ', hτ'F, hτ'⟩ := hc.2 _ hwcτ
  obtain ⟨a, hadef⟩ : ∃ a, a = τ - τ' := ⟨_, rfl⟩
  have hwa : w a = w (c - τ) := by
    have : a = -(c - τ) + (c - τ') := by rw [hadef]; ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have ha0 : a ≠ 0 := by intro h; rw [h, map_zero] at hwa; exact hwcτ.ne' hwa.symm
  have haF : a ∈ F := hadef ▸ sub_mem hτF hτ'F
  have hτc : τ - c ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hcτ
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = a / (τ - c) := ⟨_, rfl⟩
  have hZ0 : Z ≠ 0 := hZdef ▸ div_ne_zero ha0 hτc
  have hwZ : w Z = 1 := by
    rw [hZdef, map_div₀, hwa, Valuation.map_sub_swap w τ c]; exact div_self hwcτ.ne'
  have hcZ : τ - a * Z⁻¹ = c := by rw [hZdef]; field_simp; ring
  have hZh : Z ∈ henselization w F := by
    rw [← hE, hZdef]; exact div_mem (hFE' _ haF) (sub_mem (hFE' _ hτF) hcE)
  refine ⟨Z, hZh, hwZ, ?_, ?_⟩
  · have hZint : IsIntegral F Z := hZh.1.isIntegral
    let τF : F := ⟨τ, hτF⟩
    let aF : F := ⟨a, haF⟩
    let g : Polynomial F := (minpoly F c).comp (C τF - C aF * X)
    have evg : ∀ y : Ω, eval₂ (algebraMap F Ω) y g = aeval (τ - a * y) (minpoly F c) := by
      intro y
      simp only [g, eval₂_comp, eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, aeval_def]
      rfl
    have hg0 : g ≠ 0 := by
      intro h
      rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
      · exact minpoly.ne_zero hint h
      · have := congrArg (AddMonoidAlgebra.coeff · 1) h
        simp only [coeff_sub, coeff_C, coeff_C_mul, coeff_X_one] at this
        simp at this
        exact ha0 (congrArg Subtype.val this)
    have key : ∀ y : Ω, y ≠ 0 → eval₂ (algebraMap F Ω) y g.reverse = 0 →
        aeval (τ - a * y⁻¹) (minpoly F c) = 0 := by
      intro y hy h
      let _ := invertibleOfNonzero (inv_ne_zero hy)
      have := eval₂_reverse_mul_pow (algebraMap F Ω) y⁻¹ g
      rw [invOf_eq_inv, inv_inv, h, zero_mul, evg] at this
      exact this.symm
    have hPZ : aeval Z g.reverse = 0 := by
      let _ := invertibleOfNonzero (inv_ne_zero hZ0)
      have := eval₂_reverse_mul_pow (algebraMap F Ω) Z⁻¹ g
      rw [invOf_eq_inv, inv_inv, evg, hcZ, minpoly.aeval] at this
      rw [aeval_def]
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (inv_ne_zero hZ0))
    have hdvd : minpoly F Z ∣ g.reverse := minpoly.dvd F Z hPZ
    intro r hr hrZ
    have hrP : eval₂ (algebraMap F Ω) r g.reverse = 0 := by
      have hr' := (mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hZint))).1 hr
      rw [← eval_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdvd) hr'
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [eval₂_at_zero, coeff_zero_reverse] at hrP
      exact leadingCoeff_ne_zero.2 hg0 ((map_eq_zero_iff _ (algebraMap F Ω).injective).1 hrP)
    have hψ := key r hr0 hrP
    obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = τ - a * r⁻¹ := ⟨_, rfl⟩
    rw [← hψdef] at hψ
    by_cases hψc : ψ = c
    · exfalso; apply hrZ
      have : a * r⁻¹ = τ - c := by rw [← hψc, hψdef]; ring
      rw [hZdef, eq_div_iff hτc, ← this, mul_comm a, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
    · have hψT : ψ ∈ ((minpoly F c).map (algebraMap F Ω)).roots.toFinset.erase c :=
        Finset.mem_erase.2 ⟨hψc, Multiset.mem_toFinset.2 ((mem_roots hf0).2
          (by rw [IsRoot, eval_map, ← aeval_def]; exact hψ))⟩
      have h1 := hεT ψ hψT
      have h2 : w (τ - ψ) = w (c - ψ) := by
        have : τ - ψ = (c - ψ) - (c - τ) := by ring
        rw [this, Valuation.map_sub_eq_of_lt_left _ (lt_of_lt_of_le hτ h1)]
      have h3 : τ - ψ = a * r⁻¹ := by rw [hψdef]; ring
      rw [h3, map_mul, map_inv₀, hwa] at h2
      have h4 : w (c - τ) < w (c - τ) * (w r)⁻¹ := by rw [h2]; exact lt_of_lt_of_le hτ h1
      have h5 : 1 < (w r)⁻¹ := by
        by_contra hh
        exact absurd h4 (not_lt.2 (mul_le_of_le_one_right' (not_lt.1 hh)))
      exact (one_lt_inv₀ (valuation_pos hr0)).1 h5
  · rw [← hcZ]
    have h1 : ∀ x ∈ F, x ∈ F ⊔ k⟮Z⟯ := fun x hx => (le_sup_left : F ≤ F ⊔ k⟮Z⟯) hx
    exact sub_mem (h1 _ hτF) (mul_mem (h1 _ haF) (inv_mem
      ((le_sup_right : k⟮Z⟯ ≤ F ⊔ k⟮Z⟯) (mem_adjoin_simple_self k Z))))

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationPrimitiveElement
