import Foliation.Curves.Local.Derivations.ValueGroup

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section
variable [IsUltrametricDist Ω]

theorem nu_sum_mul_xpow_eq_iInf (hF : F.IsMonomialFrame) (s t : Finset ℝ) (cf : ℝ → Ω)
    (hs : ∀ γ ∈ s, γ ∈ divisibleValueGroup K ∧ cf γ ∈ residueCoordAlgClosure F) (ht : ∀ γ, γ ∈ t ↔ γ ∈ s ∧ cf γ ≠ 0) :
    addVal (∑ γ ∈ s, cf γ * F.valuePow γ) = ⨅ γ ∈ t, ((γ : ℝ) : EReal) := by
  classical
  have hts : t ⊆ s := fun γ hγ => ((ht γ).mp hγ).1
  have hsum : ∑ γ ∈ s, cf γ * F.valuePow γ = ∑ γ ∈ t, cf γ * F.valuePow γ := by
    refine (Finset.sum_subset hts fun γ hγs hγt => ?_).symm
    have : cf γ = 0 := by
      by_contra hne; exact hγt ((ht γ).mpr ⟨hγs, hne⟩)
    rw [this, zero_mul]
  rcases t.eq_empty_or_nonempty with h0 | hne
  · rw [hsum, h0, Finset.sum_empty, nu_zero']
    simp
  · set γ0 := t.min' hne with hγ0def
    have hγ0 : γ0 ∈ t := t.min'_mem hne
    have hnorm : ∀ γ ∈ t, ‖cf γ * F.valuePow γ‖ = Real.exp (-γ) := fun γ hγ => by
      obtain ⟨hγs, hcf⟩ := (ht γ).mp hγ
      rw [norm_mul, isTrivialNormOn_residueCoordAlgClosure hF _ (hs γ hγs).2 hcf, one_mul, norm_xpow_eq_exp_neg'' hF (hs γ hγs).1]
    have hmax := norm_sum_eq_of_max t (fun γ => cf γ * F.valuePow γ) hγ0 fun γ hγ hne' => by
      rw [hnorm γ hγ, hnorm γ0 hγ0]
      exact Real.exp_lt_exp.mpr (neg_lt_neg (lt_of_le_of_ne (t.min'_le γ hγ) (Ne.symm hne')))
    have hne0 : ∑ γ ∈ t, cf γ * F.valuePow γ ≠ 0 := by
      intro h0
      rw [h0, norm_zero, hnorm γ0 hγ0] at hmax
      exact (Real.exp_pos _).ne' hmax.symm
    rw [hsum, nu_of_ne hne0]
    have hv : addValReal (∑ γ ∈ t, cf γ * F.valuePow γ) = γ0 := by
      unfold addValReal
      rw [hmax, hnorm γ0 hγ0, Real.log_exp, neg_neg]
    rw [hv]
    apply le_antisymm
    · exact le_iInf₂ fun γ hγ => EReal.coe_le_coe_iff.mpr (t.min'_le γ hγ)
    · exact iInf₂_le γ0 hγ0

theorem pos_nu_of_norm_lt_one {e : Ω} (he : ‖e‖ < 1) : 0 < addVal e := by
  have := (coe_lt_nu_iff' e 0).mpr (by rw [neg_zero, Real.exp_zero]; exact he)
  simpa using this

theorem norm_lt_one_of_pos_nu {e : Ω} (he : 0 < addVal e) : ‖e‖ < 1 := by
  have := (coe_lt_nu_iff' e 0).mp (by simpa using he)
  rwa [neg_zero, Real.exp_zero] at this

theorem existsUnique_unit_xpow_decomp (hS : IsCompletedAlgClosureSetup K) (hF : F.IsMonomialFrame) {h : Ω} (h0 : h ≠ 0) :
    ∃! p : Ω × Ω, p.1 ∈ residueCoordAlgClosure F ∧ p.1 ≠ 0 ∧ 0 < addVal p.2 ∧ h = p.1 * F.valuePow (addValReal h) * (1 + p.2) := by
  have hγ := addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS h0
  set x := F.valuePow (addValReal h) with hx
  have hx0 : x ≠ 0 := hF.valuePow_ne_zero _ hγ
  have hxn : ‖x‖ = ‖h‖ := by
    rw [hx, norm_xpow_eq_exp_neg'' hF hγ]
    unfold addValReal
    rw [neg_neg, Real.exp_log (norm_pos_iff.mpr h0)]
  set a := h / x with ha
  have ha1 : ‖a‖ = 1 := by rw [ha, norm_div, hxn, div_self (norm_ne_zero_iff.mpr h0)]
  obtain ⟨c, hc, hac⟩ := exists_residueCoordAlgClosure_near hS hF ha1.le
  have hc1 : ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hF c hc (by
    intro hc0; rw [hc0, sub_zero, ha1] at hac; exact lt_irrefl _ hac)
  have hc0 : c ≠ 0 := by intro h'; rw [h', norm_zero] at hc1; exact zero_ne_one hc1
  refine ⟨(c, a / c - 1), ⟨hc, hc0, pos_nu_of_norm_lt_one ?_, ?_⟩, ?_⟩
  · rw [show a / c - 1 = (a - c) / c by field_simp, norm_div, hc1, div_one]; exact hac
  · simp only [add_sub_cancel, ha]
    field_simp
  · rintro ⟨c', e'⟩ ⟨hc', hc'0, he', hh⟩
    simp only at hc' hc'0 he' hh
    have hc'1 : ‖c'‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hF c' hc' hc'0
    have he'1 : ‖e'‖ < 1 := norm_lt_one_of_pos_nu he'
    have hae : a = c' * (1 + e') := by
      rw [ha, hh]; field_simp
    have hac' : ‖a - c'‖ < 1 := by
      rw [hae, show c' * (1 + e') - c' = c' * e' by ring, norm_mul, hc'1, one_mul]; exact he'1
    have hcc : ‖c - c'‖ < 1 := by
      have := IsUltrametricDist.norm_add_le_max (c - a) (a - c')
      rw [sub_add_sub_cancel, norm_sub_rev c a] at this
      exact lt_of_le_of_lt this (max_lt hac hac')
    have heq : c' = c := by
      by_contra hne
      have := isTrivialNormOn_residueCoordAlgClosure hF (c - c') (sub_mem hc hc') (sub_ne_zero.mpr (Ne.symm hne))
      rw [this] at hcc; exact lt_irrefl _ hcc
    subst heq
    refine Prod.ext rfl ?_
    simp only
    rw [hae]; field_simp; ring

theorem decompositionGroup_action_xpow_t_residueCoordAlgClosure (hF : F.IsMonomialFrame) {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) :
    (∀ γ ∈ divisibleValueGroup K, ∀ a : algClosureInCompletion K, (a : Ω) = F.valuePow γ →
      ∃ ζ : Ω, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧ ((σ a : algClosureInCompletion K) : Ω) = ζ * F.valuePow γ) ∧
    (∀ j, ∀ a : algClosureInCompletion K, (a : Ω) = F.residueCoord j → σ a = a) ∧
    (∀ a : algClosureInCompletion K, (a : Ω) ∈ residueCoordAlgClosure F → ((σ a : algClosureInCompletion K) : Ω) ∈ residueCoordAlgClosure F) := by
  refine ⟨fun γ hγ a ha => ?_, fun j a ha => hσ.1 a (by rw [ha]; exact hF.residueCoord_mem j),
    fun a ha => decompositionGroup_apply_mem_relAlgClosure hσ ?_ ha⟩
  · obtain ⟨N, hN, hNK⟩ := exists_pow_xpow_mem hF hγ
    have hx0 := hF.valuePow_ne_zero γ hγ
    have hfix : σ (a ^ N) = a ^ N := hσ.1 _ (by push_cast; rw [ha]; exact hNK)
    refine ⟨((σ a : algClosureInCompletion K) : Ω) / F.valuePow γ, ⟨N, hN, ?_⟩, (div_mul_cancel₀ _ hx0).symm⟩
    rw [div_pow, ← ha]
    have h1 : (((σ a) ^ N : algClosureInCompletion K) : Ω) = ((a ^ N : algClosureInCompletion K) : Ω) := by rw [← _root_.map_pow, hfix]
    push_cast at h1
    rw [h1, div_self (pow_ne_zero _ (by rw [ha]; exact hx0))]
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hF.residueCoord_mem j

end

open Classical in
theorem c1L1 (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) : MonomialExpansionFacts K F := by
  haveI := h.1.2.1
  have hS : IsCompletedAlgClosureSetup K := h.1.2.2
  have hF : F.IsMonomialFrame := h.2
  refine ⟨isTrivialNormOn_residueCoordAlgClosure hF, fun a ha => exists_residueCoordAlgClosure_near hS hF ha, ?_, algebraicIndependent_x_t hF,
    fun x hx => existsUnique_unit_xpow_decomp hS hF hx, fun σ hσ => decompositionGroup_action_xpow_t_residueCoordAlgClosure hF hσ⟩
  intro s cf hs
  exact nu_sum_mul_xpow_eq_iInf hF s _ cf hs fun γ => Finset.mem_filter

end Foliation.Curves.Local.Derivations
