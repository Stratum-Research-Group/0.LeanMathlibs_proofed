import Foliation.Curves.Local.Derivations.NegLogNormBasic

open scoped NNReal Topology

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

lemma phi_le_nu_apply_sub_nu (θ : Derivation k Ω Ω) {h : Ω} (hh : h ≠ 0) : derivationOrder θ ≤ addVal (θ h) - addVal h := by
  unfold derivationOrder; exact iInf₂_le h hh

lemma phi_zero_eq_top : derivationOrder (0 : Derivation k Ω Ω) = ⊤ := by
  refine le_antisymm le_top ?_
  unfold derivationOrder
  refine le_iInf₂ fun h hh => ?_
  rw [Derivation.zero_apply, nu_zero', EReal.top_sub (by rw [Ne, nu_eq_top_iff']; exact hh)]

lemma phi_ne_top {θ : Derivation k Ω Ω} (hθ : θ ≠ 0) : derivationOrder θ ≠ ⊤ := by
  obtain ⟨h, hh⟩ : ∃ h, θ h ≠ 0 := by
    by_contra H
    push Not at H
    exact hθ (Derivation.ext fun a => by rw [H a, Derivation.zero_apply])
  have h0 : h ≠ 0 := by rintro rfl; simp at hh
  have := phi_le_nu_apply_sub_nu θ h0
  rw [nu_of_ne hh, nu_of_ne h0, ← EReal.coe_sub] at this
  intro htop
  rw [htop] at this
  exact EReal.coe_ne_top _ (top_le_iff.mp this)

lemma phi_eq_top_iff (θ : Derivation k Ω Ω) : derivationOrder θ = ⊤ ↔ θ = 0 :=
  ⟨fun h => by by_contra hθ; exact phi_ne_top hθ h, fun h => h ▸ phi_zero_eq_top⟩

lemma phi_add_nu_le (θ : Derivation k Ω Ω) (h : Ω) : derivationOrder θ + addVal h ≤ addVal (θ h) := by
  by_cases hh : h = 0
  · subst hh; rw [map_zero, nu_zero']; exact le_top
  have := phi_le_nu_apply_sub_nu θ hh
  rw [nu_of_ne hh] at this ⊢
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mp this

lemma phi_coe_toReal {θ : Derivation k Ω Ω} (hb : IsBoundedDerivation θ) (hθ : θ ≠ 0) :
    (((derivationOrder θ).toReal : ℝ) : EReal) = derivationOrder θ :=
  EReal.coe_toReal (phi_ne_top hθ) (ne_of_gt hb)

section vL
variable (L : IntermediateField k Ω)

lemma differentialVal_le (ω : BoundedDifferentials L) (θ : boundedDerivationsKilling L) (hθ : θ ≠ 0) :
    differentialVal L ω ≤ addVal (ω θ) - derivationOrder (θ : Derivation k Ω Ω) := by
  unfold differentialVal; exact iInf₂_le θ hθ

lemma le_differentialVal_iff (ω : BoundedDifferentials L) (c : EReal) :
    c ≤ differentialVal L ω ↔ ∀ θ : boundedDerivationsKilling L, θ ≠ 0 → c ≤ addVal (ω θ) - derivationOrder (θ : Derivation k Ω Ω) := by
  unfold differentialVal; simp only [le_iInf_iff]

lemma boundedDerivationsKilling_coe_ne_zero {θ : boundedDerivationsKilling L} (h : θ ≠ 0) : (θ : Derivation k Ω Ω) ≠ 0 := by
  simpa using h

lemma differentialVal_zero : differentialVal L (0 : BoundedDifferentials L) = ⊤ := by
  refine top_le_iff.mp ((le_differentialVal_iff L 0 ⊤).mpr fun θ hθ => ?_)
  rw [LinearMap.zero_apply, nu_zero', EReal.top_sub (phi_ne_top (boundedDerivationsKilling_coe_ne_zero L hθ))]

lemma nu_add_differentialVal_le (h : Ω) (ω : BoundedDifferentials L) : addVal h + differentialVal L ω ≤ differentialVal L (h • ω) := by
  by_cases hh : h = 0
  · rw [hh, zero_smul, differentialVal_zero]; exact le_top
  refine (le_differentialVal_iff L _ _).mpr fun θ hθ => ?_
  have h1 := differentialVal_le L ω θ hθ
  rw [LinearMap.smul_apply, smul_eq_mul, nu_mul', nu_of_ne hh]
  calc ((addValReal h : ℝ) : EReal) + differentialVal L ω ≤ ((addValReal h : ℝ) : EReal) + (addVal (ω θ) - derivationOrder (θ : Derivation k Ω Ω)) :=
        add_le_add le_rfl h1
    _ = ((addValReal h : ℝ) : EReal) + addVal (ω θ) - derivationOrder (θ : Derivation k Ω Ω) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]

lemma differentialVal_smul {h : Ω} (hh : h ≠ 0) (ω : BoundedDifferentials L) : differentialVal L (h • ω) = addVal h + differentialVal L ω := by
  refine le_antisymm ?_ (nu_add_differentialVal_le L h ω)
  have := nu_add_differentialVal_le L h⁻¹ (h • ω)
  rw [smul_smul, inv_mul_cancel₀ hh, one_smul, nu_inv' hh, nu_of_ne hh] at this
  rw [nu_of_ne hh]
  calc differentialVal L (h • ω) = ((addValReal h : ℝ) : EReal) + (-((addValReal h : ℝ) : EReal) + differentialVal L (h • ω)) := by
        rw [← add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]
    _ ≤ _ := add_le_add le_rfl this

lemma nu_neg_one_eq_zero : addVal (-1 : Ω) = 0 := by
  rw [nu_neg', nu_of_ne one_ne_zero]; simp [addValReal]

lemma differentialVal_neg (ω : BoundedDifferentials L) : differentialVal L (-ω) = differentialVal L ω := by
  rw [← neg_one_smul Ω ω, differentialVal_smul L (neg_ne_zero.mpr one_ne_zero), nu_neg_one_eq_zero, zero_add]

variable [IsUltrametricDist Ω]

lemma min_differentialVal_le_differentialVal_add (ω ω' : BoundedDifferentials L) : min (differentialVal L ω) (differentialVal L ω') ≤ differentialVal L (ω + ω') := by
  refine (le_differentialVal_iff L _ _).mpr fun θ hθ => ?_
  rw [LinearMap.add_apply]
  rcases le_total (addVal (ω θ)) (addVal (ω' θ)) with hab | hab
  · calc min (differentialVal L ω) (differentialVal L ω') ≤ differentialVal L ω := min_le_left _ _
      _ ≤ addVal (ω θ) - derivationOrder (θ : Derivation k Ω Ω) := differentialVal_le L ω θ hθ
      _ = min (addVal (ω θ)) (addVal (ω' θ)) - derivationOrder (θ : Derivation k Ω Ω) := by rw [min_eq_left hab]
      _ ≤ _ := EReal.sub_le_sub (min_le_nu_add' _ _) le_rfl
  · calc min (differentialVal L ω) (differentialVal L ω') ≤ differentialVal L ω' := min_le_right _ _
      _ ≤ addVal (ω' θ) - derivationOrder (θ : Derivation k Ω Ω) := differentialVal_le L ω' θ hθ
      _ = min (addVal (ω θ)) (addVal (ω' θ)) - derivationOrder (θ : Derivation k Ω Ω) := by rw [min_eq_right hab]
      _ ≤ _ := EReal.sub_le_sub (min_le_nu_add' _ _) le_rfl

lemma differentialVal_add_eq_of_lt {ω ω' : BoundedDifferentials L} (hlt : differentialVal L ω < differentialVal L ω') : differentialVal L (ω + ω') = differentialVal L ω := by
  have key : differentialVal L (ω + ω') ≤ differentialVal L ω := by
    by_contra H
    push Not at H
    have := min_differentialVal_le_differentialVal_add L (ω + ω') (-ω')
    rw [add_neg_cancel_right, differentialVal_neg] at this
    exact absurd this (not_le.mpr (lt_min H hlt))
  exact le_antisymm key (by simpa [min_eq_left hlt.le] using min_differentialVal_le_differentialVal_add L ω ω')

lemma differentialVal_add_eq_of_ne {ω ω' : BoundedDifferentials L} (hne : differentialVal L ω ≠ differentialVal L ω') :
    differentialVal L (ω + ω') = min (differentialVal L ω) (differentialVal L ω') := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [min_eq_left hlt.le]; exact differentialVal_add_eq_of_lt L hlt
  · rw [min_eq_right hlt.le, add_comm]; exact differentialVal_add_eq_of_lt L hlt

lemma differentialVal_eq_top_iff (hB : ∀ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω → IsBoundedDerivation θ) (ω : BoundedDifferentials L) :
    differentialVal L ω = ⊤ ↔ ω = 0 := by
  refine ⟨fun H => ?_, fun h => h ▸ differentialVal_zero L⟩
  ext θ
  rw [LinearMap.zero_apply]
  by_contra hne
  have hθ : θ ≠ 0 := by rintro rfl; exact hne (map_zero ω)
  have h1 := differentialVal_le L ω θ hθ
  rw [H, ← phi_coe_toReal (hB _ θ.2.1) (boundedDerivationsKilling_coe_ne_zero L hθ), nu_of_ne hne, ← EReal.coe_sub]
    at h1
  exact EReal.coe_ne_top _ (top_le_iff.mp h1)

end vL

section bound

theorem exists_le_nu_apply_of_finiteDimensional [CompleteSpace Ω] (hnt : ∃ a : Ω, a ≠ 0 ∧ ‖a‖ ≠ 1)
    {V : Type*} [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V]
    (p : V → EReal) (p_top : ∀ v, p v = ⊤ ↔ v = 0) (p_bot : ∀ v, p v ≠ ⊥)
    (p_smul : ∀ (c : Ω) (v : V), c ≠ 0 → p (c • v) = addVal c + p v)
    (p_add : ∀ v w, min (p v) (p w) ≤ p (v + w)) (f : V →ₗ[Ω] Ω) :
    ∃ C : ℝ, ∀ v, p v + (C : EReal) ≤ addVal (f v) := by
  classical
  have hp : ∀ v, v ≠ 0 → (((p v).toReal : ℝ) : EReal) = p v := fun v hv =>
    EReal.coe_toReal (by rw [Ne, p_top]; exact hv) (p_bot v)
  let N : V → ℝ := fun v => if v = 0 then 0 else Real.exp (-(p v).toReal)
  have N0 : N 0 = 0 := by simp [N]
  have Nne : ∀ v, v ≠ 0 → N v = Real.exp (-(p v).toReal) := fun v hv => by simp [N, hv]
  have Nnn : ∀ v, 0 ≤ N v := fun v => by
    by_cases hv : v = 0
    · rw [hv, N0]
    · rw [Nne v hv]; exact (Real.exp_pos _).le
  have hneg : ∀ v, p (-v) = p v := fun v => by
    rw [← neg_one_smul Ω v, p_smul _ _ (neg_ne_zero.mpr one_ne_zero), nu_neg_one_eq_zero, zero_add]
  let Nrm : AddGroupNorm V :=
    { toFun := N
      map_zero' := N0
      add_le' := fun v w => by
        by_cases hvw : v + w = 0
        · rw [hvw, N0]; exact add_nonneg (Nnn v) (Nnn w)
        by_cases hv : v = 0
        · subst hv; rw [zero_add, N0, zero_add]
        by_cases hw : w = 0
        · subst hw; rw [add_zero, N0, add_zero]
        rw [Nne _ hvw, Nne _ hv, Nne _ hw]
        have h1 := p_add v w
        rw [← hp _ hvw, ← hp _ hv, ← hp _ hw] at h1
        rcases le_total (p v).toReal (p w).toReal with h | h
        · rw [min_eq_left (EReal.coe_le_coe_iff.mpr h), EReal.coe_le_coe_iff] at h1
          have := Real.exp_le_exp.mpr (neg_le_neg h1)
          linarith [Real.exp_pos (-(p w).toReal)]
        · rw [min_eq_right (EReal.coe_le_coe_iff.mpr h), EReal.coe_le_coe_iff] at h1
          have := Real.exp_le_exp.mpr (neg_le_neg h1)
          linarith [Real.exp_pos (-(p v).toReal)]
      neg' := fun v => by
        by_cases hv : v = 0
        · subst hv; simp
        show N (-v) = N v
        rw [Nne _ (neg_ne_zero.mpr hv), Nne _ hv, hneg]
      eq_zero_of_map_eq_zero' := fun v hv => by
        by_contra hne
        have : N v = 0 := hv
        rw [Nne v hne] at this
        exact (Real.exp_pos _).ne' this }
  have hsmul : ∀ (c : Ω) (v : V), N (c • v) = ‖c‖ * N v := fun c v => by
    by_cases hc : c = 0
    · subst hc; simp [N0]
    by_cases hv : v = 0
    · subst hv; simp [N0]
    have hcv : c • v ≠ 0 := smul_ne_zero hc hv
    rw [Nne _ hcv, Nne _ hv]
    have h1 := p_smul c v hc
    rw [← hp _ hcv, ← hp _ hv, nu_of_ne hc, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
    rw [h1, neg_add, Real.exp_add]
    congr 1
    unfold addValReal
    rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hc)]
  obtain ⟨a, ha0, ha1⟩ := hnt
  have hnt' : ∃ x : Ω, 1 < ‖x‖ := by
    rcases lt_or_gt_of_ne ha1 with h | h
    · exact ⟨a⁻¹, by rw [norm_inv]; exact one_lt_inv₀ (norm_pos_iff.mpr ha0) |>.mpr h⟩
    · exact ⟨a, h⟩
  let _ : NontriviallyNormedField Ω := { toNormedField := ‹NormedField Ω›, non_trivial := hnt' }
  let _ : NormedAddCommGroup V := Nrm.toNormedAddCommGroup
  let _ : NormedSpace Ω V := ⟨fun c v => le_of_eq (hsmul c v)⟩
  let g : V →L[Ω] Ω := LinearMap.toContinuousLinearMap f
  refine ⟨-Real.log (max ‖g‖ 1), fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; rw [map_zero, nu_zero']; exact le_top
  by_cases hfv : f v = 0
  · rw [hfv, nu_zero']; exact le_top
  have hb : ‖f v‖ ≤ max ‖g‖ 1 * N v := by
    have := g.le_opNorm v
    calc ‖f v‖ = ‖g v‖ := rfl
      _ ≤ ‖g‖ * ‖v‖ := this
      _ ≤ max ‖g‖ 1 * N v := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nnn v)
  rw [Nne v hv] at hb
  have hM : 0 < max ‖g‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfpos : 0 < ‖f v‖ := norm_pos_iff.mpr hfv
  have hl := Real.log_le_log hfpos hb
  rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  rw [← hp v hv, nu_of_ne hfv, ← EReal.coe_add, EReal.coe_le_coe_iff]
  unfold addValReal
  linarith

end bound

end Foliation.Curves.Local.Derivations
