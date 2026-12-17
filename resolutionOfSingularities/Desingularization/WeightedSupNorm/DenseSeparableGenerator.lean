import Desingularization.WeightedSupNorm.SeparableApproximation

open Polynomial Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem exists_one_lt_norm_of_small (Kc : Subfield Kb) (hsmall : ∀ r : ℝ, 0 < r → ∃ c ∈ Kc, c ≠ 0 ∧ ‖c‖ ≤ r) :
    ∃ x ∈ Kc, 1 < ‖x‖ := by
  obtain ⟨c, hc, hc0, hc2⟩ := hsmall (1 / 2) (by norm_num)
  refine ⟨c⁻¹, Kc.inv_mem hc, ?_⟩
  rw [norm_inv]
  have : 0 < ‖c‖ := norm_pos_iff.2 hc0
  rw [lt_inv_comm₀ (by norm_num) this]; linarith

theorem exists_isSeparable_generator_of_dense [CompleteSpace Kb] (Kc L : Subfield Kb) (hLc : L ≤ Kc) (hc : IsClosed (Kc : Set Kb))
    (hsmall : ∀ r : ℝ, 0 < r → ∃ c ∈ Kc, c ≠ 0 ∧ ‖c‖ ≤ r)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε) (θ₀ : Kb) (hsep : IsSeparable Kc θ₀) :
    ∃ θ₁ : Kb, IsSeparable L θ₁ ∧
      Kc ⊔ Subfield.closure {θ₁} = Kc ⊔ Subfield.closure {θ₀} := by
  have hnt := exists_one_lt_norm_of_small Kc hsmall
  obtain ⟨c, hcK, hc0, f, hfm, hfc, hfθ, hf'θ⟩ := exists_mul_simpleRoot_monic_integral Kc hsmall θ₀ hsep
  set θ := c * θ₀ with hθdef
  have hK1 : Kc ⊔ Subfield.closure {θ} = Kc ⊔ Subfield.closure {θ₀} := sup_closure_mul_eq Kc hcK hc0 θ₀
  have hf1 : ∀ i, ‖f.coeff i‖ ≤ 1 := fun i => (hfc i).2
  have hθ1 : ‖θ‖ ≤ 1 := norm_le_one_of_isRoot_monic f hfm hf1 hfθ
  set d := ‖f.derivative.eval θ‖ with hd
  have d0 : 0 < d := norm_pos_iff.2 hf'θ
  have d1 : d ≤ 1 := norm_eval_derivative_le_one f hf1 hθ1
  set ε := d ^ 2 / 2 with hε
  have ε0 : 0 < ε := by positivity
  have εd2 : ε < d ^ 2 := by rw [hε]; linarith [pow_pos d0 2]
  have εd : ε < d := by rw [hε]; nlinarith
  have ε1 : ε ≤ 1 := by linarith
  obtain ⟨f₁, hf₁c, hg⟩ := exists_integral_poly_approx Kc L hdense f hfc ε0 ε1
  have hf₁1 : ∀ i, ‖f₁.coeff i‖ ≤ 1 := fun i => (hf₁c i).2
  set g := f₁ - f with hgdef
  have gev : ∀ y : Kb, ‖y‖ ≤ 1 → ‖f₁.eval y - f.eval y‖ ≤ ε := fun y hy => by
    have := norm_eval_le_of_coeff_le g ε0.le hg hy; rwa [hgdef, eval_sub] at this
  have gdv : ∀ y : Kb, ‖y‖ ≤ 1 → ‖f₁.derivative.eval y - f.derivative.eval y‖ ≤ ε := fun y hy => by
    have := norm_eval_derivative_le_of_coeff_le g ε0.le hg hy; rwa [hgdef, derivative_sub, eval_sub] at this
  have hθint : IsIntegral Kc θ := isIntegral_of_mem_sup_closure Kc hsep.isIntegral (hK1 ▸ mem_sup_closure_self Kc θ)
  have hK1c : IsClosed ((Kc ⊔ Subfield.closure {θ} : Subfield Kb) : Set Kb) := isClosed_sup_closure_of_isIntegral Kc hc hnt hθint
  have hf₁d : ‖f₁.derivative.eval θ‖ = d := norm_eq_of_norm_sub_lt (lt_of_le_of_lt (gdv θ hθ1) εd)
  have hf₁θ : ‖f₁.eval θ‖ < ‖f₁.derivative.eval θ‖ ^ 2 := by
    rw [hf₁d]
    have := gev θ hθ1; rw [hfθ, sub_zero] at this; linarith
  obtain ⟨θ₁, hθ₁K, hθ₁0, hθ₁θ, hθ₁d, hθ₁1⟩ := exists_root_of_norm_eval_lt_sq _ hK1c f₁ hf₁1
    (fun i => mem_sup_closure_of_mem Kc θ (hLc (hf₁c i).1)) θ hθ1 (mem_sup_closure_self Kc θ) hf₁θ
  rw [hf₁d] at hθ₁θ hθ₁d
  have hθ₁int : IsIntegral Kc θ₁ := isIntegral_of_mem_sup_closure Kc hθint hθ₁K
  have hK2c : IsClosed ((Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) : Set Kb) :=
    isClosed_sup_closure_of_isIntegral Kc hc hnt hθ₁int
  have hfd1 : ‖f.derivative.eval θ₁‖ = d := by
    rw [← hθ₁d]
    refine norm_eq_of_norm_sub_lt ?_
    rw [← norm_neg, neg_sub, hθ₁d]; exact lt_of_le_of_lt (gdv θ₁ hθ₁1) εd
  have hfθ₁ : ‖f.eval θ₁‖ < ‖f.derivative.eval θ₁‖ ^ 2 := by
    rw [hfd1]
    have := gev θ₁ hθ₁1; rw [hθ₁0, zero_sub, norm_neg] at this; linarith
  obtain ⟨θ₂, hθ₂K, hθ₂0, hθ₂θ, -, -⟩ := exists_root_of_norm_eval_lt_sq _ hK2c f hf1
    (fun i => mem_sup_closure_of_mem Kc θ₁ (hfc i).1) θ₁ hθ₁1 (mem_sup_closure_self Kc θ₁) hfθ₁
  rw [hfd1] at hθ₂θ
  have heq : θ = θ₂ := by
    refine eq_of_roots_near_of_norm_eval_derivative f hf1 hθ1 hfθ hθ₂0 (by rw [sub_self, norm_zero]; exact d0) ?_
    have e : θ₂ - θ = (θ₂ - θ₁) + (θ₁ - θ) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hθ₂θ hθ₁θ)
  refine ⟨θ₁, isSeparable_of_isSimpleRoot L f₁ (fun i => (hf₁c i).1) hθ₁0 ?_, ?_⟩
  · intro h0; rw [h0, norm_zero] at hθ₁d; linarith
  · rw [← hK1]
    exact sup_closure_eq_of_mem_of_mem Kc hθ₁K (heq ▸ hθ₂K)

end Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions
