import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.DerivationsAtZero.Defs
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def representative (w : Valuation Ω ℝ≥0) (p : ℕ) (K : IntermediateField k Ω) (b y h c : Ω) (f : K[X]) : Prop :=
  KummerExtension.IsKummerPair w K b h c ∧ f.natDegree < p ∧ aeval ((b - h) / c) f = y

noncomputable def valuation (b h c : Ω) (f : K[X]) : Ω := aeval ((b - h) / c) (derivative f) / c

theorem unique_of_same {p : ℕ} {z : Ω} (hdeg : (minpoly K z).natDegree = p) {f₁ f₂ : K[X]} (h₁ : f₁.natDegree < p)
    (h₂ : f₂.natDegree < p) (h : aeval z f₁ = aeval z f₂) : f₁ = f₂ := by
  by_contra hne
  have h0 : f₁ - f₂ ≠ 0 := sub_ne_zero.2 hne
  have h1 : aeval z (f₁ - f₂) = 0 := by rw [map_sub, h, sub_self]
  have h2 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K z h0 h1)
  have h3 := natDegree_sub_le f₁ f₂
  rw [hdeg] at h2
  omega

theorem representative_change {p : ℕ} {b y h₁ c₁ h₂ c₂ : Ω} {f : K[X]} (R : representative w p K b y h₁ c₁ f) (P₂ : KummerExtension.IsKummerPair w K b h₂ c₂) :
    ∃ f' : K[X], representative w p K b y h₂ c₂ f' ∧ valuation b h₂ c₂ f' = valuation b h₁ c₁ f := by
  obtain ⟨⟨hh₁, hc₁, hc₁0, -⟩, hd, hy⟩ := R
  obtain ⟨hh₂, hc₂, hc₂0, -⟩ := id P₂
  let e : K := ⟨(h₂ - h₁) / c₁, div_mem (sub_mem hh₂ hh₁) hc₁⟩
  let d : K := ⟨c₂ / c₁, div_mem hc₂ hc₁⟩
  have hz : aeval ((b - h₂) / c₂) (C e + C d * X : K[X]) = (b - h₁) / c₁ := by
    simp only [map_add, map_mul, aeval_C, aeval_X]
    change (h₂ - h₁) / c₁ + c₂ / c₁ * ((b - h₂) / c₂) = _
    field_simp
    ring
  refine ⟨f.comp (C e + C d * X), ⟨P₂, ?_, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt ?_ hd
    calc (f.comp (C e + C d * X)).natDegree ≤ f.natDegree * (C e + C d * X : K[X]).natDegree := natDegree_comp_le
      _ ≤ f.natDegree * 1 := Nat.mul_le_mul_left _ (by
          refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact (natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = f.natDegree := mul_one _
  · rw [aeval_comp, hz, hy]
  · unfold valuation
    rw [derivative_comp, map_mul, aeval_comp, hz]
    have hd' : aeval ((b - h₂) / c₂) (derivative (C e + C d * X : K[X])) = c₂ / c₁ := by
      simp only [derivative_add, derivative_C, zero_add, derivative_mul, zero_mul, derivative_X, mul_one, aeval_C]
      rfl
    rw [hd']
    field_simp

theorem valuation_aeval_le_one {f : K[X]} (hf : HasIntegralCoeffs w f) {z : Ω} (hz : w z ≤ 1) : w (aeval z f) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hf i) (pow_le_one₀ zero_le hz)

theorem aeval_mem {K' : IntermediateField k Ω} (hK : K ≤ K') (f : K[X]) {z : Ω} (hz : z ∈ K') : aeval z f ∈ K' := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hK (f.coeff i).2) (pow_mem hz i)

theorem coeffs_divByMonic {f g : K[X]} (hf : HasIntegralCoeffs w f) (hg : HasIntegralCoeffs w g) (hm : g.Monic) : HasIntegralCoeffs w (f /ₘ g) := by
  have hsub : ∀ {q : K[X]}, HasIntegralCoeffs w q → (↑q.coeffs : Set K) ⊆ (IsAdmissibleExtension w K : Set K) := by
    intro q hq c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact hq n
  have e1 : (f.toSubring (IsAdmissibleExtension w K) (hsub hf)).map (IsAdmissibleExtension w K).subtype = f := map_toSubring f (IsAdmissibleExtension w K) (hsub hf)
  have e2 : (g.toSubring (IsAdmissibleExtension w K) (hsub hg)).map (IsAdmissibleExtension w K).subtype = g := map_toSubring g (IsAdmissibleExtension w K) (hsub hg)
  have hm' : (g.toSubring (IsAdmissibleExtension w K) (hsub hg)).Monic := (monic_toSubring g (IsAdmissibleExtension w K) (hsub hg)).2 hm
  intro i
  rw [← e1, ← e2, ← map_divByMonic _ hm', coeff_map]
  exact ((f.toSubring (IsAdmissibleExtension w K) (hsub hf) /ₘ g.toSubring (IsAdmissibleExtension w K) (hsub hg)).coeff i).2

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction
