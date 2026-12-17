import Mathlib

noncomputable section

namespace LargeCharacteristic

namespace ExpansionContinuity

open MvPowerSeries

variable {σ A : Type*} [Fintype σ] [LinearOrder σ] [CommRing A]

def LowOrder (N : ℕ) (g : MvPowerSeries σ A) : Prop :=
  ∀ b : σ →₀ ℕ, b.degree < N → coeff b g = 0

def part (g : MvPowerSeries σ A) (i : σ) : MvPowerSeries σ A := fun c =>
  if ∀ s < i, c s = 0 then coeff (c + Finsupp.single i 1) g else 0

theorem coeff_part (g : MvPowerSeries σ A) (i : σ) (c : σ →₀ ℕ) :
    coeff c (part g i) = if ∀ s < i, c s = 0 then coeff (c + Finsupp.single i 1) g else 0 :=
  rfl

theorem coeff_X_mul (i : σ) (f : MvPowerSeries σ A) (b : σ →₀ ℕ) :
    coeff b (X i * f) = if Finsupp.single i 1 ≤ b then coeff (b - Finsupp.single i 1) f else 0 := by
  rw [X_def, coeff_monomial_mul, one_mul]

theorem eq_sum_X_mul_part {g : MvPowerSeries σ A} (h0 : constantCoeff g = 0) :
    g = ∑ i, X i * part g i := by
  classical
  ext b
  rw [map_sum]
  simp_rw [coeff_X_mul, coeff_part]
  by_cases hb : b = 0
  · subst hb
    rw [coeff_zero_eq_constantCoeff_apply, h0]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [if_neg]
    intro h
    have := h i
    simp at this
  · have hsupp : b.support.Nonempty := Finsupp.support_nonempty_iff.2 hb
    set i₀ := b.support.min' hsupp with hi₀
    have hi₀b : b i₀ ≠ 0 := Finsupp.mem_support_iff.1 (Finset.min'_mem _ hsupp)
    have hlt : ∀ s < i₀, b s = 0 := by
      intro s hs
      by_contra hne
      exact absurd (Finset.min'_le _ s (Finsupp.mem_support_iff.2 hne)) (not_le.2 hs)
    have hle : Finsupp.single i₀ 1 ≤ b := by
      intro s
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact Nat.one_le_iff_ne_zero.2 hi₀b
      · exact Nat.zero_le _
    rw [Finset.sum_eq_single i₀]
    · rw [if_pos hle, if_pos, tsub_add_cancel_of_le hle]
      intro s hs
      rw [Finsupp.tsub_apply, hlt s hs]
      simp
    · intro i _ hi
      by_cases hil : Finsupp.single i 1 ≤ b
      · rw [if_pos hil, if_neg]
        intro hcond
        rcases lt_or_gt_of_ne hi with h | h
        · have h1 := hlt i h
          have h2 := hil i
          simp [h1] at h2
        · have h1 := hcond i₀ h
          rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hi] at h1
          exact hi₀b (by simpa using h1)
      · rw [if_neg hil]
    · intro h
      exact absurd (Finset.mem_univ i₀) h

theorem lowOrder_part {N : ℕ} {g : MvPowerSeries σ A} (hg : LowOrder (N + 1) g) (i : σ) :
    LowOrder N (part g i) := by
  intro c hc
  rw [coeff_part]
  split_ifs
  · refine hg _ ?_
    rw [map_add, Finsupp.degree_single]
    omega
  · rfl

section Continuity

variable {O L : Type*} [CommRing O] [CommRing L] [Algebra O L]

def zetaIdeal (ζ : σ → L) (hζ : ∀ i, IsIntegral O (ζ i)) : Ideal (integralClosure O L) :=
  Ideal.span (Set.range fun i => (⟨ζ i, hζ i⟩ : integralClosure O L))

theorem coeff_eq_sum (φ : MvPowerSeries σ A →+* MvPowerSeries σ L) (ζ : σ → L)
    (hX : ∀ i, φ (X i) = C (ζ i) + X i) {g : MvPowerSeries σ A} (h0 : constantCoeff g = 0)
    (e : σ →₀ ℕ) : coeff e (φ g) = ∑ i, (ζ i * coeff e (φ (part g i)) +
      if Finsupp.single i 1 ≤ e then coeff (e - Finsupp.single i 1) (φ (part g i)) else 0) := by
  conv_lhs => rw [eq_sum_X_mul_part h0]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hX, add_mul, map_add, coeff_C_mul, coeff_X_mul]

theorem coeff_mem_zetaIdeal_pow (φ : MvPowerSeries σ A →+* MvPowerSeries σ L) (ζ : σ → L)
    (hX : ∀ i, φ (X i) = C (ζ i) + X i) (hint : ∀ g e, IsIntegral O (coeff e (φ g)))
    (hζ : ∀ i, IsIntegral O (ζ i)) :
    ∀ (N : ℕ) (g : MvPowerSeries σ A), LowOrder N g → ∀ e : σ →₀ ℕ,
      (⟨coeff e (φ g), hint g e⟩ : integralClosure O L) ∈ zetaIdeal ζ hζ ^ (N - e.degree) := by
  intro N
  induction N with
  | zero =>
    intro g _ e
    rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ N ih =>
    intro g hg e
    have h0 : constantCoeff g = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hg 0 (by simp)
    have key : (⟨coeff e (φ g), hint g e⟩ : integralClosure O L) =
        ∑ i, ((⟨ζ i, hζ i⟩ : integralClosure O L) * ⟨coeff e (φ (part g i)), hint _ e⟩ +
          if Finsupp.single i 1 ≤ e then
            (⟨coeff (e - Finsupp.single i 1) (φ (part g i)), hint _ _⟩ : integralClosure O L)
          else 0) := by
      apply Subtype.ext
      change coeff e (φ g) = _
      rw [coeff_eq_sum φ ζ hX h0 e]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    rw [key]
    refine Ideal.sum_mem _ fun i _ => Ideal.add_mem _ ?_ ?_
    · have h1 : _ ∈ zetaIdeal ζ hζ * zetaIdeal ζ hζ ^ (N - e.degree) :=
        Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩ :
          (⟨ζ i, hζ i⟩ : integralClosure O L) ∈ zetaIdeal ζ hζ) (ih _ (lowOrder_part hg i) e)
      rw [← pow_succ'] at h1
      exact Ideal.pow_le_pow_right (by omega) h1
    · split_ifs with hle
      · have h1 := ih _ (lowOrder_part hg i) (e - Finsupp.single i 1)
        have hd : (e - Finsupp.single i 1).degree + 1 = e.degree := by
          have h2 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single] at h2
          exact h2
        exact Ideal.pow_le_pow_right (by omega) h1
      · exact Ideal.zero_mem _

theorem eq_of_agree [IsNoetherianRing (integralClosure O L)] [IsDomain (integralClosure O L)]
    (φ ψ : MvPowerSeries σ A →+* MvPowerSeries σ L) (ζ : σ → L) (hζ : ∀ i, IsIntegral O (ζ i))
    (hφX : ∀ i, φ (X i) = C (ζ i) + X i) (hψX : ∀ i, ψ (X i) = C (ζ i) + X i)
    (hC : ∀ a, φ (C a) = ψ (C a))
    (hφ : ∀ g e, IsIntegral O (coeff e (φ g))) (hψ : ∀ g e, IsIntegral O (coeff e (ψ g)))
    (htop : zetaIdeal ζ hζ ≠ ⊤) : φ = ψ := by
  classical
  have hpoly : φ.comp (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := A)) =
      ψ.comp (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := A)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_C, hC]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X, hφX, hψX]
  ext g e
  set x : integralClosure O L := ⟨coeff e (φ g), hφ g e⟩ - ⟨coeff e (ψ g), hψ g e⟩ with hx
  have hmem : ∀ N, x ∈ zetaIdeal ζ hζ ^ (N - e.degree) := by
    intro N
    set P : MvPowerSeries σ A := ((truncTotal N g : MvPolynomial σ A) : MvPowerSeries σ A)
      with hPdef
    have hr : LowOrder N (g - P) := by
      intro b hb
      rw [map_sub, hPdef, MvPolynomial.coeff_coe, coeff_truncTotal _ hb, sub_self]
    have hP : φ P = ψ P := by
      have h := congrArg (fun F => F (truncTotal N g)) hpoly
      simpa only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply] using h
    have h1 := coeff_mem_zetaIdeal_pow φ ζ hφX hφ hζ N _ hr e
    have h2 := coeff_mem_zetaIdeal_pow ψ ζ hψX hψ hζ N _ hr e
    have e' : x = ⟨coeff e (φ (g - P)), hφ _ e⟩ - ⟨coeff e (ψ (g - P)), hψ _ e⟩ := by
      apply Subtype.ext
      simp only [hx, AddSubgroupClass.coe_sub, map_sub, hP]
      ring
    rw [e']
    exact Ideal.sub_mem _ h1 h2
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (zetaIdeal ζ hζ) htop
  have hin : x ∈ ⨅ i, zetaIdeal ζ hζ ^ i := Ideal.mem_iInf.2 fun M => by
    have h3 := hmem (M + e.degree)
    rwa [Nat.add_sub_cancel] at h3
  rw [hbot, Ideal.mem_bot, hx, sub_eq_zero] at hin
  exact congrArg Subtype.val hin

end Continuity

end ExpansionContinuity

end LargeCharacteristic

end
