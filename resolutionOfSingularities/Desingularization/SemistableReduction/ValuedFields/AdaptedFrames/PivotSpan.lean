import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MonomialWeight
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeightedDigits
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {M : ℕ} {κ : Type u} [Field κ]

theorem weight_lt_zero (N a : ℕ) : WeightLt N a (0 : MvPolynomial (Fin M) κ) := ⟨by simp, by simp⟩

theorem weight_lt_neg {N a : ℕ} {H : MvPolynomial (Fin M) κ} (h : WeightLt N a H) : WeightLt N a (-H) :=
  ⟨by rw [totalDegree_neg]; exact h.1, fun γ hγ => h.2 γ (by simpa using hγ)⟩

theorem totalDegree_C_mul_le (c : κ) (G : MvPolynomial (Fin M) κ) :
    (C c * G).totalDegree ≤ G.totalDegree := by
  rw [← smul_eq_C_mul]
  exact totalDegree_smul_le c G

theorem weight_lt_C_mul {N a : ℕ} (c : κ) {G : MvPolynomial (Fin M) κ} (h : WeightLt N a G) : WeightLt N a (C c * G) :=
  ⟨(totalDegree_C_mul_le c G).trans h.1, fun γ hγ => h.2 γ (by
    rw [mem_support_iff, coeff_C_mul] at hγ
    exact mem_support_iff.mpr (right_ne_zero_of_mul hγ))⟩

theorem weight_lt_sub_leading (N a : ℕ) (G R : MvPolynomial (Fin M) κ) (β : Fin M →₀ ℕ) (hG : WeightLt N (a + 1) G)
    (hβ : weight N β = a) (hβd : β.degree ≤ N) (hR : WeightLt N a R) :
    WeightLt N a (G - C (G.coeff β) * (MvPolynomial.monomial β 1 + R)) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hG.1 ?_), ?_⟩
  · refine (totalDegree_C_mul_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ hR.1))
    exact (totalDegree_monomial_le β 1).trans hβd
  · intro γ hγ
    rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul, MvPolynomial.coeff_add_apply, coeff_monomial] at hγ
    by_cases hγβ : β = γ
    · subst hγβ
      by_cases hRβ : R.coeff β = 0
      · simp [hRβ] at hγ
      · have := hR.2 β (mem_support_iff.mpr hRβ)
        omega
    · rw [if_neg hγβ, zero_add] at hγ
      by_cases hRγ : R.coeff γ = 0
      · rw [hRγ, mul_zero, sub_zero] at hγ
        have hs := mem_support_iff.mpr hγ
        have h1 := hG.2 γ hs
        have hd : γ.degree ≤ N := (degree_le_of_mem hs).trans hG.1
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact h
        · exact absurd (weight_injective hβd hd (hβ.trans h.symm)) hγβ
      · exact hR.2 γ (mem_support_iff.mpr hRγ)

theorem constant_mem (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)) (c : κ) : C c ∈ Cb := by
  simpa using Cb.algebraMap_mem c

theorem span_eq_of_pivots (N : ℕ) (I : Ideal (MvPolynomial (Fin M) κ))
    (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)) (hI : ∀ G ∈ I, G ∈ Cb) {m : ℕ}
    (α : Fin m → (Fin M →₀ ℕ)) (y : Fin m → MvPolynomial (Fin M) κ) (mem : ∀ i, y i ∈ Cb)
    (lead : ∀ i, WeightLt N (weight N (α i)) (y i - MvPolynomial.monomial (α i) 1))
    (piv : ∀ β : Fin M →₀ ℕ, β.degree ≤ N → (∃ G ∈ Cb, WeightLt N (weight N β) (G - MvPolynomial.monomial β 1)) →
      (∀ H, WeightLt N (weight N β) H → MvPolynomial.monomial β 1 - H ∉ I) → ∃ i, α i = β) :
    ∀ a, ∀ G ∈ Cb, WeightLt N a G → ∃ c : Fin m → κ, (∀ i, a ≤ weight N (α i) → c i = 0) ∧
      G - ∑ i, C (c i) * y i ∈ I := by
  intro a
  induction a with
  | zero =>
    intro G _ hG
    have : G = 0 := by
      ext γ
      by_contra h
      exact absurd (hG.2 γ (mem_support_iff.mpr (by simpa using h))) (Nat.not_lt_zero _)
    exact ⟨0, fun _ _ => rfl, by simp [this]⟩
  | succ a ih =>
    intro G hGC hG
    by_cases hex : ∃ β ∈ G.support, weight N β = a
    · obtain ⟨β, hβs, hβ⟩ := hex
      have hβd : β.degree ≤ N := (degree_le_of_mem hβs).trans hG.1
      have hc : G.coeff β ≠ 0 := mem_support_iff.mp hβs
      by_cases hp : ∀ H, WeightLt N (weight N β) H → MvPolynomial.monomial β 1 - H ∉ I
      · have hw : ∃ G' ∈ Cb, WeightLt N (weight N β) (G' - MvPolynomial.monomial β 1) := by
          refine ⟨C (G.coeff β)⁻¹ * G, Cb.mul_mem (constant_mem Cb _) hGC, ?_⟩
          have := weight_lt_sub_leading N a (C (G.coeff β)⁻¹ * G) 0 β (weight_lt_C_mul _ hG) hβ hβd (weight_lt_zero N a)
          rw [coeff_C_mul, inv_mul_cancel₀ hc, map_one, one_mul, add_zero] at this
          rwa [hβ]
        obtain ⟨i, rfl⟩ := piv β hβd hw hp
        have hR := lead i
        rw [hβ] at hR
        have hG' := weight_lt_sub_leading N a G (y i - MvPolynomial.monomial (α i) 1) (α i) hG hβ hβd hR
        rw [add_sub_cancel] at hG'
        obtain ⟨c', hc'0, hc'I⟩ := ih _ (Cb.sub_mem hGC (Cb.mul_mem (constant_mem Cb _) (mem i))) hG'
        refine ⟨(c' + Pi.single i (G.coeff (α i)) : Fin m → κ), ?_, ?_⟩
        · intro i' hi'
          have hne : i' ≠ i := by
            rintro rfl
            omega
          simp [hne, hc'0 i' (by omega)]
        · have hs : ∑ i', C (((c' + Pi.single i (G.coeff (α i))) : Fin m → κ) i') * y i' =
              ∑ i', C (c' i') * y i' + C (G.coeff (α i)) * y i := by
            simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hb
              simp [Pi.single_apply, hb]
            · simp
          rw [hs]
          convert hc'I using 1
          ring
      · push Not at hp
        obtain ⟨H, hH, hHI⟩ := hp
        rw [hβ] at hH
        have hG' := weight_lt_sub_leading N a G (-H) β hG hβ hβd (weight_lt_neg hH)
        have hmem : G - C (G.coeff β) * (MvPolynomial.monomial β 1 + -H) ∈ Cb :=
          Cb.sub_mem hGC (Cb.mul_mem (constant_mem Cb _) (hI _ (by rwa [← sub_eq_add_neg])))
        obtain ⟨c', hc'0, hc'I⟩ := ih _ hmem hG'
        refine ⟨c', fun i hi => hc'0 i (by omega), ?_⟩
        have : G - ∑ i, C (c' i) * y i = (G - C (G.coeff β) * (MvPolynomial.monomial β 1 + -H) -
            ∑ i, C (c' i) * y i) + C (G.coeff β) * (MvPolynomial.monomial β 1 - H) := by ring
        rw [this]
        exact add_mem hc'I (I.mul_mem_left _ hHI)
    · push Not at hex
      have hGa : WeightLt N a G := ⟨hG.1, fun γ hγ =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (hG.2 γ hγ)) (hex γ hγ)⟩
      obtain ⟨c', hc'0, hc'I⟩ := ih G hGC hGa
      exact ⟨c', fun i hi => hc'0 i (by omega), hc'I⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeightedDigits
