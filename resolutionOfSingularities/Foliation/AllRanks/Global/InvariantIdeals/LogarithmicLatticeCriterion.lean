import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

section Abstract

variable {L : Type*} [Field L]

lemma leibniz_map_one (D : L → L) (hmul : ∀ x y, D (x * y) = x * D y + y * D x) : D 1 = 0 := by
  have h := hmul 1 1
  simp only [one_mul, mul_one] at h
  linear_combination -h

lemma dlog_mul (D : L → L) (hmul : ∀ x y, D (x * y) = x * D y + y * D x) {s g : L} (hs : s ≠ 0) (hg : g ≠ 0) :
    D (s * g) / (s * g) = D s / s + D g / g := by
  rw [hmul]
  field_simp
  ring

lemma dlog_inv (D : L → L) (hmul : ∀ x y, D (x * y) = x * D y + y * D x) {f : L} (hf : f ≠ 0) :
    D f / f = -(D f⁻¹ / f⁻¹) := by
  have h0 : f * D f⁻¹ + f⁻¹ * D f = 0 := by
    rw [← hmul, mul_inv_cancel₀ hf, leibniz_map_one D hmul]
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination h0

theorem val_dlog_nonneg (μ : AddValuation L (WithTop ℤ)) (D : L → L)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x)
    (hO : ∀ x, 0 ≤ μ x → 0 ≤ μ (D x)) (hm : ∀ x, 0 < μ x → 0 < μ (D x))
    (s : L) (hs : μ s = ((1 : ℤ) : WithTop ℤ)) :
    ∀ f : L, f ≠ 0 → 0 ≤ μ (D f / f) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hs
    exact WithTop.top_ne_coe hs
  have hds : 0 ≤ μ (D s / s) := by
    have hpos := hm s (by rw [hs]; exact_mod_cast (one_pos : (0:ℤ) < 1))
    rw [AddValuation.map_div, hs]
    cases h : μ (D s) with
    | top => simp
    | coe a =>
      rw [h] at hpos
      have ha : (0 : ℤ) < a := by exact_mod_cast hpos
      rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
      exact_mod_cast (by omega : (0 : ℤ) ≤ a - 1)
  have nat_case : ∀ n : ℕ, ∀ f : L, μ f = (((n : ℤ)) : WithTop ℤ) → 0 ≤ μ (D f / f) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      rw [AddValuation.map_div, hf]
      have := hO f (by rw [hf]; exact_mod_cast (le_refl (0:ℤ)))
      simpa using this
    | succ n ih =>
      intro f hf
      have hf0 : f ≠ 0 := by
        intro h
        rw [h, AddValuation.map_zero] at hf
        exact WithTop.top_ne_coe hf
      set g := f / s with hgdef
      have hg0 : g ≠ 0 := div_ne_zero hf0 hs0
      have hg : μ g = (((n : ℤ)) : WithTop ℤ) := by
        rw [hgdef, AddValuation.map_div, hf, hs, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1
        push_cast
        ring
      have hfsg : f = s * g := by
        rw [hgdef]
        field_simp
      rw [hfsg, dlog_mul D hmul hs0 hg0]
      exact le_trans (le_min hds (ih g hg)) (AddValuation.map_add μ _ _)
  intro f hf
  have hne : μ f ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact hf
  obtain ⟨m, hm'⟩ := WithTop.ne_top_iff_exists.1 hne
  rcases le_or_gt 0 m with h0 | h0
  · apply nat_case m.toNat f
    rw [← hm']
    congr 1
    omega
  · have hfi : f⁻¹ ≠ 0 := inv_ne_zero hf
    have hvi : μ f⁻¹ = ((((-m).toNat : ℕ) : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_inv, ← hm']
      rw [show (((-m).toNat : ℕ) : ℤ) = -m by omega]
      rfl
    have := nat_case _ f⁻¹ hvi
    rw [dlog_inv D hmul hf, AddValuation.map_neg]
    exact this

end Abstract

section Concrete

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def restrictDerivationFun (K' : IntermediateField k E) (θ : Derivation k E E) (hθ : θ ∈ derivationsPreserving K') (x : K') : K' :=
  ⟨θ x, hθ x x.2⟩

lemma restrictDerivationFun_mul (K' : IntermediateField k E) (θ : Derivation k E E) (hθ : θ ∈ derivationsPreserving K') (x y : K') :
    restrictDerivationFun K' θ hθ (x * y) = x * restrictDerivationFun K' θ hθ y + y * restrictDerivationFun K' θ hθ x := by
  apply Subtype.ext
  simp [restrictDerivationFun, Derivation.leibniz, smul_eq_mul]

end Concrete

open Statement.CompleteModels

theorem mem_valuationLogDerivations_iff_dlog : MemValuationLogDerivationsIff := by
  intro k E _ _ _ _ _ _ K' μ hdiv θ hθ
  obtain ⟨s, hs⟩ := hdiv.2.1 1
  constructor
  · rintro ⟨_, hO, hm⟩
    intro f hf hf0
    have hO' : ∀ x : K', 0 ≤ μ x → 0 ≤ μ (restrictDerivationFun K' θ hθ x) := by
      intro x hx
      obtain ⟨h, hv⟩ := hO (x : E) ⟨x.2, by simpa using hx⟩
      simpa [restrictDerivationFun] using hv
    have hm' : ∀ x : K', 0 < μ x → 0 < μ (restrictDerivationFun K' θ hθ x) := by
      intro x hx
      obtain ⟨h, hv⟩ := hm (x : E) ⟨x.2, by simpa using hx⟩
      simpa [restrictDerivationFun] using hv
    have hf0' : (⟨f, hf⟩ : K') ≠ 0 := by
      intro h
      exact hf0 (congrArg Subtype.val h)
    have key := val_dlog_nonneg μ (restrictDerivationFun K' θ hθ) (restrictDerivationFun_mul K' θ hθ) hO' hm' s hs ⟨f, hf⟩ hf0'
    have hmem : θ f / f ∈ K' := K'.div_mem (hθ f hf) hf
    refine ⟨hmem, ?_⟩
    convert key using 2
    apply Subtype.ext
    simp [restrictDerivationFun]
  · intro H
    refine ⟨hθ, ?_, ?_⟩
    · rintro x ⟨hx, hv⟩
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨by simpa using K'.zero_mem, ?_⟩
        have : (⟨θ 0, by simpa using K'.zero_mem⟩ : K') = 0 := Subtype.ext (by simp)
        rw [this, AddValuation.map_zero]
        exact le_top
      · obtain ⟨h1, hv1⟩ := H x hx hx0
        refine ⟨hθ x hx, ?_⟩
        have : (⟨θ x, hθ x hx⟩ : K') = ⟨θ x / x, h1⟩ * ⟨x, hx⟩ := by
          apply Subtype.ext
          simp only [IntermediateField.coe_mul]
          field_simp
        rw [this, AddValuation.map_mul]
        exact add_nonneg hv1 hv
    · rintro x ⟨hx, hv⟩
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨by simpa using K'.zero_mem, ?_⟩
        have : (⟨θ 0, by simpa using K'.zero_mem⟩ : K') = 0 := Subtype.ext (by simp)
        rw [this, AddValuation.map_zero]
        exact WithTop.coe_lt_top 0
      obtain ⟨h1, hv1⟩ := H x hx hx0
      refine ⟨hθ x hx, ?_⟩
      have : (⟨θ x, hθ x hx⟩ : K') = ⟨θ x / x, h1⟩ * ⟨x, hx⟩ := by
        apply Subtype.ext
        simp only [IntermediateField.coe_mul]
        field_simp
      rw [this, AddValuation.map_mul]
      exact lt_of_lt_of_le hv (le_add_of_nonneg_left hv1)

end Foliation.AllRanks.Global.InvariantIdeals
