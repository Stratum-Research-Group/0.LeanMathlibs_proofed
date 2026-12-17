import Foliation.Curves.GlobalStep.KummerStepLemmas

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra Statement.CompleteModels

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem val_eq_intCast_of_ne_zero (μ : AddValuation L (WithTop ℤ)) {x : L} (hx : x ≠ 0) : ∃ a : ℤ, μ x = a := by
  have h1 : μ x ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hx
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h1
  exact ⟨a, ha.symm⟩

theorem val_inv_eq_neg_of_val_eq (μ : AddValuation L (WithTop ℤ)) {x : L} {a : ℤ} (hx : μ x = a) (hx0 : x ≠ 0) :
    μ x⁻¹ = ((-a : ℤ) : WithTop ℤ) := by
  obtain ⟨b, hb⟩ := val_eq_intCast_of_ne_zero μ (inv_ne_zero hx0)
  have h3 : μ (x * x⁻¹) = μ x + μ x⁻¹ := AddValuation.map_mul μ x x⁻¹
  rw [mul_inv_cancel₀ hx0, AddValuation.map_one, hx, hb] at h3
  have : (0 : ℤ) = a + b := by exact_mod_cast h3
  rw [hb]; congr 1; omega

theorem derivation_pow_of_eq_mul (θ : Derivation k L L) {t c : L} (htc : θ t = t * c) (N : ℕ) :
    θ (t ^ N) = t ^ N * ((N : L) * c) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Derivation.leibniz, ih, htc, smul_eq_mul, smul_eq_mul]; push_cast; ring

variable (S : Subalgebra k L) (μ : AddValuation L (WithTop ℤ)) (hS : {f : L | 0 ≤ μ f} = (S : Set L))
include hS

theorem mem_dvr_iff_val_nonneg {x : L} : x ∈ S ↔ 0 ≤ μ x := by
  have : x ∈ (S : Set L) ↔ x ∈ {f : L | 0 ≤ μ f} := by rw [hS]
  exact this

theorem val_pos_of_isNonunitIn {x : L} (hx : x ∈ S) (hn : IsNonunitIn (S : Set L) x) (hx0 : x ≠ 0) : 0 < μ x := by
  rcases hn with h | h
  · exact absurd h hx0
  obtain ⟨a, ha⟩ := val_eq_intCast_of_ne_zero μ hx0
  have h1 := (mem_dvr_iff_val_nonneg S μ hS).1 hx
  have h2 : ¬ 0 ≤ μ x⁻¹ := fun h' => h ((mem_dvr_iff_val_nonneg S μ hS).2 h')
  rw [val_inv_eq_neg_of_val_eq μ ha hx0] at h2
  rw [ha] at h1 ⊢
  have : (0 : ℤ) ≤ a := by exact_mod_cast h1
  have : ¬ (0 : ℤ) ≤ -a := fun h' => h2 (by exact_mod_cast h')
  exact_mod_cast (by omega : (0 : ℤ) < a)

theorem mem_maximalIdealSqSet_of_two_le_val (hsurj : ∀ z : ℤ, ∃ f : L, μ f = z) {x : L} (hx : ((2 : ℤ) : WithTop ℤ) ≤ μ x) : x ∈ maximalIdealSqSet S := by
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, Ideal.zero_mem _, rfl⟩
  obtain ⟨t, ht⟩ := hsurj 1
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have htS : t ∈ S := (mem_dvr_iff_val_nonneg S μ hS).2 (by rw [ht]; exact_mod_cast (by norm_num : (0 : ℤ) ≤ 1))
  have htn : IsNonunitIn (S : Set L) t := by
    right; intro h
    have := (mem_dvr_iff_val_nonneg S μ hS).1 h
    rw [val_inv_eq_neg_of_val_eq μ ht ht0] at this
    exact absurd (by exact_mod_cast this : (0 : ℤ) ≤ -1) (by norm_num)
  obtain ⟨a, ha⟩ := val_eq_intCast_of_ne_zero μ hx0
  have ha2 : (2 : ℤ) ≤ a := by rw [ha] at hx; exact_mod_cast hx
  have htt0 : t * t ≠ 0 := mul_ne_zero ht0 ht0
  have htt : μ (t * t) = ((2 : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, ht]; norm_cast
  set w := x * (t * t)⁻¹ with hw
  have hwS : w ∈ S := by
    rw [mem_dvr_iff_val_nonneg S μ hS, hw, AddValuation.map_mul, ha, val_inv_eq_neg_of_val_eq μ htt htt0]
    exact_mod_cast (by omega : (0 : ℤ) ≤ a + -2)
  have hxe : x = t * t * w := by rw [hw]; field_simp
  refine ⟨⟨t, htS⟩ * ⟨t, htS⟩ * ⟨w, hwS⟩, ?_, by rw [hxe]; rfl⟩
  have htM : (⟨t, htS⟩ : S) ∈ maximalIdealOf k S := Ideal.subset_span htn
  rw [pow_two]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul htM htM)

theorem zero_mem_maximalIdealSqSet : (0 : L) ∈ maximalIdealSqSet S := ⟨0, Ideal.zero_mem _, rfl⟩

theorem val_le_val_derivation_of_val_nonneg (θ : Derivation k L L) (hθS : ∀ s ∈ S, θ s ∈ S) {t : L} (ht : μ t = ((1 : ℤ) : WithTop ℤ))
    (ht0 : t ≠ 0) {c : L} (hcS : c ∈ S) (htc : θ t = t * c) {f : L} (hf : f ≠ 0) (hf0 : 0 ≤ μ f) :
    μ f ≤ μ (θ f) := by
  obtain ⟨b, hb⟩ := val_eq_intCast_of_ne_zero μ hf
  have hb0 : (0 : ℤ) ≤ b := by rw [hb] at hf0; exact_mod_cast hf0
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
  have htN0 : t ^ N ≠ 0 := pow_ne_zero _ ht0
  have htN : μ (t ^ N) = ((N : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ht]; norm_cast; simp
  set u := f * (t ^ N)⁻¹ with hu
  have hu0 : μ u = ((0 : ℤ) : WithTop ℤ) := by
    rw [hu, AddValuation.map_mul, hb, val_inv_eq_neg_of_val_eq μ htN htN0]; norm_cast; simp
  have huS : u ∈ S := (mem_dvr_iff_val_nonneg S μ hS).2 (by rw [hu0]; rfl)
  have hfe : f = t ^ N * u := by rw [hu]; field_simp
  have hθf : θ f = t ^ N * (θ u + u * ((N : L) * c)) := by
    rw [hfe, Derivation.leibniz, derivation_pow_of_eq_mul θ htc N, smul_eq_mul, smul_eq_mul]; ring
  have hin : θ u + u * ((N : L) * c) ∈ S :=
    S.add_mem (hθS u huS) (S.mul_mem huS (S.mul_mem (S.natCast_mem N) hcS))
  rw [hθf, AddValuation.map_mul, htN, hb]
  have := (mem_dvr_iff_val_nonneg S μ hS).1 hin
  calc (((N : ℤ)) : WithTop ℤ) = ((N : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
    _ ≤ ((N : ℤ) : WithTop ℤ) + μ (θ u + u * ((N : L) * c)) := add_le_add (le_refl _) this

theorem val_le_val_derivation_of_logDer_uniformizer (θ : Derivation k L L) (hθS : ∀ s ∈ S, θ s ∈ S) {t : L} (ht : μ t = ((1 : ℤ) : WithTop ℤ))
    (ht0 : t ≠ 0) {c : L} (hcS : c ∈ S) (htc : θ t = t * c) {f : L} (hf : f ≠ 0) : μ f ≤ μ (θ f) := by
  by_cases hf0 : 0 ≤ μ f
  · exact val_le_val_derivation_of_val_nonneg S μ hS θ hθS ht ht0 hcS htc hf hf0
  obtain ⟨b, hb⟩ := val_eq_intCast_of_ne_zero μ hf
  have hfi0 : f⁻¹ ≠ 0 := inv_ne_zero hf
  have hbi := val_inv_eq_neg_of_val_eq μ hb hf
  have hb' : b < 0 := by
    by_contra h; exact hf0 (by rw [hb]; exact_mod_cast (not_lt.1 h))
  have hge := val_le_val_derivation_of_val_nonneg S μ hS θ hθS ht ht0 hcS htc hfi0 (by rw [hbi]; exact_mod_cast (by omega : (0 : ℤ) ≤ -b))
  have hinv : θ f⁻¹ = -(f⁻¹ ^ 2) * θ f := by rw [Derivation.leibniz_inv, smul_eq_mul]
  rw [hinv, AddValuation.map_mul, AddValuation.map_neg, AddValuation.map_pow, hbi] at hge
  by_cases hθ0 : θ f = 0
  · rw [hθ0, AddValuation.map_zero]; exact le_top
  obtain ⟨d, hd⟩ := val_eq_intCast_of_ne_zero μ hθ0
  rw [hd] at hge ⊢; rw [hb]
  have : -b ≤ 2 * (-b) + d := by
    have h2 : ((2 : ℕ) • ((-b : ℤ) : WithTop ℤ)) = ((2 * (-b) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
    rw [h2] at hge
    exact_mod_cast hge
  exact_mod_cast (by omega : b ≤ d)

theorem orderOfDerivationEq_zero_of_isLogCanonicalAt_dvr (hsurj : ∀ z : ℤ, ∃ f : L, μ f = z) (θ : Derivation k L L) (hθS : ∀ s ∈ S, θ s ∈ S)
    {t : L} (htS : t ∈ S) (htn : IsNonunitIn (S : Set L) t) (htsq : t ∉ maximalIdealSqSet S) {c : L} (hcS : c ∈ S)
    (htc : θ t = t * c) (hgood : IsLogCanonicalAt k S θ) : OrderOfDerivationEq μ θ 1 (0 : WithTop ℤ) := by
  have ht0 : t ≠ 0 := by rintro rfl; exact htsq (zero_mem_maximalIdealSqSet S μ hS)
  obtain ⟨a, ha⟩ := val_eq_intCast_of_ne_zero μ ht0
  have hpos := val_pos_of_isNonunitIn S μ hS htS htn ht0
  rw [ha] at hpos
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast hpos
  have ha2 : a < 2 := by
    by_contra h
    exact htsq (mem_maximalIdealSqSet_of_two_le_val S μ hS hsurj (by rw [ha]; exact WithTop.coe_le_coe.2 (not_lt.1 h)))
  have ht : μ t = ((1 : ℤ) : WithTop ℤ) := by rw [ha]; congr 1; omega
  have hge := fun f (hf : f ≠ 0) => val_le_val_derivation_of_logDer_uniformizer S μ hS θ hθS ht ht0 hcS htc hf
  refine ⟨fun f hf => by simpa using hge f hf, ?_⟩
  simp only [one_nsmul, add_zero]
  rcases hgood with ⟨s, hs, hθs⟩ | h
  · have hθs0 : θ s ≠ 0 := fun h0 => hθs (Or.inl h0)
    have hθsi : (θ s)⁻¹ ∈ S := by
      by_contra h'; exact hθs (Or.inr h')
    obtain ⟨d, hd⟩ := val_eq_intCast_of_ne_zero μ hθs0
    have hd0 : d = 0 := by
      have h1 := (mem_dvr_iff_val_nonneg S μ hS).1 (hθS s hs)
      have h2 := (mem_dvr_iff_val_nonneg S μ hS).1 hθsi
      rw [val_inv_eq_neg_of_val_eq μ hd hθs0] at h2; rw [hd] at h1
      have : (0 : ℤ) ≤ d := by exact_mod_cast h1
      have : (0 : ℤ) ≤ -d := by exact_mod_cast h2
      omega
    subst hd0
    by_cases hs0 : μ s = 0
    · have hsne : s ≠ 0 := by rintro rfl; simp at hs0
      exact ⟨s, hsne, by rw [hd, hs0]; rfl⟩
    · have hspos : 0 < μ s := lt_of_le_of_ne ((mem_dvr_iff_val_nonneg S μ hS).1 hs) (Ne.symm hs0)
      have h1s : μ (1 + s) = 0 := by
        rw [AddValuation.map_add_eq_of_lt_left μ (by rw [AddValuation.map_one]; exact hspos),
          AddValuation.map_one]
      refine ⟨1 + s, fun h0 => by rw [h0, AddValuation.map_zero] at h1s; exact WithTop.top_ne_zero h1s, ?_⟩
      rw [map_add, Derivation.map_one_eq_zero, zero_add, hd, h1s]; rfl
  · obtain ⟨z, hz, hzn, hθz⟩ := h 1
    simp only [Function.iterate_one] at hθz
    have hz0 : z ≠ 0 := by rintro rfl; exact hθz (by rw [Derivation.map_zero]; exact zero_mem_maximalIdealSqSet S μ hS)
    have hθz0 : θ z ≠ 0 := fun h0 => hθz (by rw [h0]; exact zero_mem_maximalIdealSqSet S μ hS)
    have hzp := val_pos_of_isNonunitIn S μ hS hz hzn hz0
    obtain ⟨e1, he1⟩ := val_eq_intCast_of_ne_zero μ hz0
    obtain ⟨e2, he2⟩ := val_eq_intCast_of_ne_zero μ hθz0
    have h12 := hge z hz0
    have hlt : e2 < 2 := by
      by_contra h'
      exact hθz (mem_maximalIdealSqSet_of_two_le_val S μ hS hsurj (by rw [he2]; exact WithTop.coe_le_coe.2 (not_lt.1 h')))
    rw [he1] at hzp h12; rw [he2] at h12
    have : (0 : ℤ) < e1 := by exact_mod_cast hzp
    have : e1 ≤ e2 := by exact_mod_cast h12
    refine ⟨z, hz0, by rw [he1, he2]; congr 1; omega⟩

end

end Foliation.Curves.GlobalStep
