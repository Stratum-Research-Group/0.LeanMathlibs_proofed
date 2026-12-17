import Foliation.Curves.Local.Derivations.DerivationOrderFormValuation

open scoped Topology
universe u

namespace Foliation.Curves.Local.Derivations
open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem ereal_le_of_forall_real_le_imp_le {x y : EReal} (h : ∀ m : ℝ, (m : EReal) ≤ x → (m : EReal) ≤ y) :
    x ≤ y := by
  by_contra hxy
  push Not at hxy
  obtain ⟨m, hym, hmx⟩ := EReal.lt_iff_exists_real_btwn.1 hxy
  exact absurd (h m hmx.le) (not_le.2 hym)

theorem ereal_add_coe_sub_coe (Y : EReal) (b : ℝ) : Y + (b : EReal) - (b : EReal) = Y := by
  rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
    add_zero]

theorem ereal_coe_neg_add_coe_add (Y : EReal) (b : ℝ) : ((-b : ℝ) : EReal) + ((b : EReal) + Y) = Y := by
  rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]

theorem norm_le_exp_mul_of_le_addVal_sub (m : ℝ) {x y : Ω} (hx : x ≠ 0) (h : (m : EReal) ≤ addVal y - addVal x) :
    ‖y‖ ≤ Real.exp (-m) * ‖x‖ := by
  rw [nu_of_ne hx, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_add, coe_le_nu_iff'] at h
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  calc ‖y‖ ≤ Real.exp (-(m + addValReal x)) := h
    _ = Real.exp (-m) * ‖x‖ := by
      unfold addValReal; rw [neg_add, neg_neg, Real.exp_add, Real.exp_log hx']

theorem neg_log_le_addVal_sub_of_norm_le {C : ℝ} (hC : 0 < C) {x y : Ω} (hx : x ≠ 0) (h : ‖y‖ ≤ C * ‖x‖) :
    ((-Real.log C : ℝ) : EReal) ≤ addVal y - addVal x := by
  rw [nu_of_ne hx, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_add, coe_le_nu_iff']
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold addValReal
  rw [neg_add, neg_neg, neg_neg, Real.exp_add, Real.exp_log hC, Real.exp_log hx']
  exact h

theorem addVal_add_derivationOrder_le_smul (θ : Derivation k Ω Ω) {h : Ω} (hh : h ≠ 0) :
    addVal h + derivationOrder θ ≤ derivationOrder (h • θ) := by
  refine le_iInf₂ fun g hg => ?_
  rw [Derivation.smul_apply, smul_eq_mul, nu_mul', nu_of_ne hh, nu_of_ne hg, sub_eq_add_neg,
    add_assoc]
  have := phi_le_nu_apply_sub_nu θ hg
  rw [nu_of_ne hg, sub_eq_add_neg] at this
  exact add_le_add le_rfl this

theorem derivationOrder_smul (θ : Derivation k Ω Ω) {h : Ω} (hh : h ≠ 0) :
    derivationOrder (h • θ) = addVal h + derivationOrder θ := by
  refine le_antisymm ?_ (addVal_add_derivationOrder_le_smul θ hh)
  have h1 := addVal_add_derivationOrder_le_smul (h • θ) (inv_ne_zero hh)
  rw [smul_smul, inv_mul_cancel₀ hh, one_smul, nu_inv' hh, nu_of_ne hh, ← EReal.coe_neg] at h1
  have h2 := add_le_add (le_refl ((addValReal h : ℝ) : EReal)) h1
  rw [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add] at h2
  rw [nu_of_ne hh]; exact h2

theorem min_derivationOrder_le_add [IsUltrametricDist Ω] (θ θ' : Derivation k Ω Ω) :
    min (derivationOrder θ) (derivationOrder θ') ≤ derivationOrder (θ + θ') := by
  refine le_iInf₂ fun g hg => ?_
  rw [Derivation.add_apply]
  have h1 := phi_le_nu_apply_sub_nu θ hg
  have h2 := phi_le_nu_apply_sub_nu θ' hg
  have h3 := min_le_nu_add' (θ g) (θ' g)
  rw [nu_of_ne hg, sub_eq_add_neg] at h1 h2 ⊢
  rcases le_total (addVal (θ g)) (addVal (θ' g)) with h | h
  · rw [min_eq_left h] at h3
    exact (min_le_left _ _).trans (h1.trans (add_le_add h3 le_rfl))
  · rw [min_eq_right h] at h3
    exact (min_le_right _ _).trans (h2.trans (add_le_add h3 le_rfl))

theorem derivationOrder_add_le_lie [IsUltrametricDist Ω] (θ θ' : Derivation k Ω Ω) :
    derivationOrder θ + derivationOrder θ' ≤ derivationOrder ⁅θ, θ'⁆ := by
  refine le_iInf₂ fun g hg => ?_
  rw [Derivation.commutator_apply]
  have a1 : derivationOrder θ + (derivationOrder θ' + addVal g) ≤ addVal (θ (θ' g)) :=
    (add_le_add le_rfl (phi_add_nu_le θ' g)).trans (phi_add_nu_le θ (θ' g))
  have a2 : derivationOrder θ' + (derivationOrder θ + addVal g) ≤ addVal (θ' (θ g)) :=
    (add_le_add le_rfl (phi_add_nu_le θ g)).trans (phi_add_nu_le θ' (θ g))
  have a3 := min_le_nu_add' (θ (θ' g)) (-θ' (θ g))
  rw [nu_neg'] at a3
  have key : derivationOrder θ + derivationOrder θ' + addVal g ≤ addVal (θ (θ' g) + -θ' (θ g)) := by
    refine le_trans ?_ a3
    refine le_min ?_ ?_
    · rw [add_assoc]; exact a1
    · rw [add_comm (derivationOrder θ) (derivationOrder θ'), add_assoc]; exact a2
  rw [nu_of_ne hg] at key ⊢
  rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
    sub_eq_add_neg (θ (θ' g))]
  exact key

theorem isBoundedDerivation_smul {θ : Derivation k Ω Ω} (hθ : IsBoundedDerivation θ) (c : Ω) : IsBoundedDerivation (c • θ) := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul]; show ⊥ < derivationOrder 0; rw [phi_zero_eq_top]; exact bot_lt_top
  show ⊥ < derivationOrder (c • θ)
  rw [derivationOrder_smul θ hc, nu_of_ne hc]
  exact EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, hθ⟩

theorem isBoundedDerivation_add [IsUltrametricDist Ω] {θ θ' : Derivation k Ω Ω} (hθ : IsBoundedDerivation θ) (hθ' : IsBoundedDerivation θ') :
    IsBoundedDerivation (θ + θ') :=
  lt_of_lt_of_le (lt_min hθ hθ') (min_derivationOrder_le_add θ θ')

variable (k Ω) in

noncomputable def boundedDerivationSubmodule [IsUltrametricDist Ω] : Submodule Ω (Derivation k Ω Ω) where
  carrier := {θ | IsBoundedDerivation θ}
  zero_mem' := by show ⊥ < derivationOrder 0; rw [phi_zero_eq_top]; exact bot_lt_top
  add_mem' := isBoundedDerivation_add
  smul_mem' c _ hθ := isBoundedDerivation_smul hθ c

theorem mem_boundedDerivations_iff [IsUltrametricDist Ω] (θ : Derivation k Ω Ω) : θ ∈ boundedDerivations k Ω ↔ IsBoundedDerivation θ := by
  constructor
  · intro h
    have hle : boundedDerivations k Ω ≤ boundedDerivationSubmodule k Ω := Submodule.span_le.2 fun θ hθ => hθ
    exact hle h
  · intro h; exact Submodule.subset_span h

theorem lie_mem_boundedDerivations [IsUltrametricDist Ω] {θ θ' : Derivation k Ω Ω} (hθ : θ ∈ boundedDerivations k Ω)
    (hθ' : θ' ∈ boundedDerivations k Ω) : ⁅θ, θ'⁆ ∈ boundedDerivations k Ω := by
  rw [mem_boundedDerivations_iff] at hθ hθ' ⊢
  exact lt_of_lt_of_le (EReal.bot_lt_add_iff.2 ⟨hθ, hθ'⟩) (derivationOrder_add_le_lie θ θ')

theorem exists_norm_le_of_isBoundedDerivation {θ : Derivation k Ω Ω} (hb : IsBoundedDerivation θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, ‖θ h‖ ≤ C * ‖h‖ := by
  obtain ⟨m, -, hm⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  refine ⟨Real.exp (-m), Real.exp_pos _, fun h => ?_⟩
  by_cases hh : h = 0
  · subst hh; simp
  exact norm_le_exp_mul_of_le_addVal_sub m hh (hm.le.trans (phi_le_nu_apply_sub_nu θ hh))

theorem neg_log_le_derivationOrder_of_norm_le {θ : Derivation k Ω Ω} {C : ℝ} (hC : 0 < C)
    (hb : ∀ h, ‖θ h‖ ≤ C * ‖h‖) : ((-Real.log C : ℝ) : EReal) ≤ derivationOrder θ :=
  le_iInf₂ fun g hg => neg_log_le_addVal_sub_of_norm_le hC hg (hb g)

theorem continuous_of_isBoundedDerivation {θ : Derivation k Ω Ω} (hb : IsBoundedDerivation θ) : Continuous θ := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_isBoundedDerivation hb
  exact AddMonoidHomClass.continuous_of_bound (θ.toLinearMap.toAddMonoidHom) C hC

end Foliation.Curves.Local.Derivations
