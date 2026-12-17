import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnramifiedOfClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

noncomputable def constAlgHom : K →ₐ[k] MvPowerSeries σ K :=
  { (C : K →+* MvPowerSeries σ K) with
    commutes' := fun c => (MvPowerSeries.algebraMap_apply (σ := σ) (A := K) (r := c)).symm }

@[simp] theorem constAlgHom_apply (f : K) : (constAlgHom (k := k) (σ := σ) f) = C f := rfl

def fractionSubalgebra (B : Subalgebra vk.integer (MvPowerSeries σ K)) : Subalgebra vk.integer (MvPowerSeries σ K) where
  carrier := {y | ∃ n ∈ B, ∃ d ∈ B, d ≠ 0 ∧ d * y = n}
  mul_mem' := by
    rintro y₁ y₂ ⟨n₁, hn₁, d₁, hd₁, h₁, e₁⟩ ⟨n₂, hn₂, d₂, hd₂, h₂, e₂⟩
    exact ⟨n₁ * n₂, B.mul_mem hn₁ hn₂, d₁ * d₂, B.mul_mem hd₁ hd₂, mul_ne_zero h₁ h₂,
      by rw [← e₁, ← e₂]; ring⟩
  add_mem' := by
    rintro y₁ y₂ ⟨n₁, hn₁, d₁, hd₁, h₁, e₁⟩ ⟨n₂, hn₂, d₂, hd₂, h₂, e₂⟩
    exact ⟨n₁ * d₂ + d₁ * n₂, B.add_mem (B.mul_mem hn₁ hd₂) (B.mul_mem hd₁ hn₂), d₁ * d₂,
      B.mul_mem hd₁ hd₂, mul_ne_zero h₁ h₂, by rw [← e₁, ← e₂]; ring⟩
  algebraMap_mem' := fun c => ⟨_, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero, one_mul _⟩

theorem le_fractionSubalgebra (B : Subalgebra vk.integer (MvPowerSeries σ K)) : B ≤ fractionSubalgebra B :=
  fun y hy => ⟨y, hy, 1, B.one_mem, one_ne_zero, one_mul y⟩

theorem map_ne_zero (ρ : K →ₐ[k] MvPowerSeries σ K) {f : K} (hf : f ≠ 0) : ρ f ≠ 0 := by
  intro h
  have : ρ f * ρ f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hf, map_one]
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem mem_fractionSubalgebra_of_adjoin_eq_top (ρ : K →ₐ[k] MvPowerSeries σ K) (B : Subalgebra vk.integer (MvPowerSeries σ K))
    (S : Set K) (hS : IntermediateField.adjoin k S = ⊤) (h : ∀ f ∈ S, ρ f ∈ fractionSubalgebra B) (f : K) :
    ρ f ∈ fractionSubalgebra B := by
  let L : IntermediateField k K :=
    { (fractionSubalgebra B).comap (ρ.restrictScalars vk.integer) with
      algebraMap_mem' := by
        intro c
        show ρ (algebraMap k K c) ∈ fractionSubalgebra B
        rw [ρ.commutes]
        exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.exists_mul_algebraMap_eq B c
      inv_mem' := by
        intro f hf'
        have hf'' : ρ f ∈ fractionSubalgebra B := hf'
        show ρ f⁻¹ ∈ fractionSubalgebra B
        obtain ⟨n, hn, d, hd, h0, e⟩ := hf''
        by_cases hf : f = 0
        · rw [hf, inv_zero, map_zero]; exact (fractionSubalgebra B).zero_mem
        · refine ⟨d, hd, n, hn, ?_, ?_⟩
          · rw [← e]; exact mul_ne_zero h0 (map_ne_zero ρ hf)
          · rw [← e, mul_assoc, ← map_mul, mul_inv_cancel₀ hf, map_one, mul_one] }
  have hle : IntermediateField.adjoin k S ≤ L :=
    IntermediateField.adjoin_le_iff.mpr (fun f hf => h f hf)
  have : f ∈ L := hle (hS ▸ IntermediateField.mem_top)
  exact this

theorem mem_fractionSubalgebra_of_forall_eq_div (ρ : K →ₐ[k] MvPowerSeries σ K) (A : Subalgebra vk.integer K)
    (B : Subalgebra vk.integer (MvPowerSeries σ K))
    (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (h : ∀ a ∈ A, ρ a ∈ B) (f : K) :
    ρ f ∈ fractionSubalgebra B := by
  obtain ⟨a, ha, b, hb, h0, rfl⟩ := hA f
  refine ⟨ρ a, h a ha, ρ b, h b hb, map_ne_zero ρ h0, ?_⟩
  rw [← map_mul]; congr 1; field_simp

def coeffsIn (A : Subalgebra vk.integer K) : Subalgebra vk.integer (MvPowerSeries σ K) where
  carrier := {F | HasCoeffsIn (A : Set K) F}
  mul_mem' := by
    intro F G hF hG d
    classical
    rw [coeff_mul]
    exact A.sum_mem fun p _ => A.mul_mem (hF _) (hG _)
  add_mem' := fun hF hG d => by rw [map_add]; exact A.add_mem (hF d) (hG d)
  algebraMap_mem' := fun c d => by
    classical
    rw [MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact A.algebraMap_mem c
    · exact A.zero_mem

theorem C_mem_coeffsIn {A : Subalgebra vk.integer K} {a : K} (ha : a ∈ A) :
    (C a : MvPowerSeries σ K) ∈ coeffsIn A := by
  intro d
  classical
  rw [coeff_C]; split_ifs; exacts [ha, A.zero_mem]

theorem X_mem_coeffsIn (A : Subalgebra vk.integer K) (i : σ) :
    (X i : MvPowerSeries σ K) ∈ coeffsIn A := by
  intro d
  classical
  rw [coeff_X]; split_ifs; exacts [A.one_mem, A.zero_mem]

noncomputable def invOnePlusMulX (T : K) (i : σ) : MvPowerSeries σ K := (1 + C T * X i)⁻¹

theorem one_add_C_mul_X_mul_invOnePlusMulX (T : K) (i : σ) : (1 + C T * X i) * invOnePlusMulX T i = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by simp)

theorem invOnePlusMulX_sub_one (T : K) (i : σ) : invOnePlusMulX T i - 1 = C T * (-(X i * invOnePlusMulX T i)) := by
  have := one_add_C_mul_X_mul_invOnePlusMulX T i
  linear_combination this

theorem invOnePlusMulX_mem_coeffsIn (hA : CoeffSpanProperties vk) {A : Subalgebra vk.integer K} {T : K} (hT : T ∈ A) (i : σ) :
    invOnePlusMulX T i ∈ coeffsIn A := by
  have h1 : (1 + C T * X i : MvPowerSeries σ K) ∈ coeffsIn A :=
    (coeffsIn A).add_mem (coeffsIn A).one_mem
      ((coeffsIn A).mul_mem (C_mem_coeffsIn hT) (X_mem_coeffsIn A i))
  have hU : IsUnitIn A (constantCoeff (1 + C T * X i : MvPowerSeries σ K)) := by
    simp only [map_add, map_one, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, add_zero]
    exact ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩
  exact (hA.coefIn_inv (R := A) h1 hU).1

noncomputable def onePlusMulXZpow (T : K) (i : σ) (n : ℤ) : MvPowerSeries σ K :=
  if 0 ≤ n then (1 + C T * X i) ^ n.toNat else invOnePlusMulX T i ^ (-n).toNat

theorem onePlusMulXZpow_mul_neg (T : K) (i : σ) (n : ℤ) : onePlusMulXZpow T i n * onePlusMulXZpow T i (-n) = 1 := by
  unfold onePlusMulXZpow
  by_cases h : 0 ≤ n <;> by_cases h' : 0 ≤ -n
  · have : n = 0 := by omega
    subst this; simp
  · rw [if_pos h, if_neg h', neg_neg, ← mul_pow, one_add_C_mul_X_mul_invOnePlusMulX, one_pow]
  · rw [if_neg h, if_pos h', ← mul_pow, mul_comm (invOnePlusMulX T i), one_add_C_mul_X_mul_invOnePlusMulX, one_pow]
  · omega

theorem apply_zpow_eq_C_mul_onePlusMulXZpow (τ : K →ₐ[k] MvPowerSeries σ K) (T y : K) (i : σ) (hy : y ≠ 0)
    (hτ : τ y = C y * (1 + C T * X i)) (n : ℤ) : τ (y ^ n) = C (y ^ n) * onePlusMulXZpow T i n := by
  unfold onePlusMulXZpow
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [zpow_natCast, map_pow, hτ, mul_pow, Int.toNat_natCast]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    subst hm
    simp only [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast]
    have hym : y ^ m ≠ 0 := pow_ne_zero _ hy
    have e1 : τ ((y ^ m)⁻¹) * τ (y ^ m) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hym, map_one]
    have e2 : (C ((y ^ m)⁻¹) * invOnePlusMulX T i ^ m) * τ (y ^ m) = 1 := by
      rw [map_pow, hτ, mul_pow]
      calc C ((y ^ m)⁻¹) * invOnePlusMulX T i ^ m * (C y ^ m * (1 + C T * X i) ^ m)
          = C ((y ^ m)⁻¹ * y ^ m) * ((1 + C T * X i) * invOnePlusMulX T i) ^ m := by
            rw [map_mul, map_pow, mul_pow]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hym, one_add_C_mul_X_mul_invOnePlusMulX, map_one, one_pow, one_mul]
    calc τ ((y ^ m)⁻¹) = τ ((y ^ m)⁻¹) * ((C ((y ^ m)⁻¹) * invOnePlusMulX T i ^ m) * τ (y ^ m)) := by
          rw [e2, mul_one]
      _ = (τ ((y ^ m)⁻¹) * τ (y ^ m)) * (C ((y ^ m)⁻¹) * invOnePlusMulX T i ^ m) := by ring
      _ = _ := by rw [e1, one_mul]

theorem expansion_prod_zpow (p : LocalPresentation vk K) (x : Fin p.N → K) (hT : IsTranslationBy p.τ x p.ε X p.T)
    (hx : ∀ i, p.ε i = true → x i ≠ 0) (a : Fin p.N → ℤ) (ha : ∀ i, p.ε i = false → a i = 0) :
    p.τ (∏ i, x i ^ a i) = C (∏ i, x i ^ a i) * ∏ i, onePlusMulXZpow p.T i (a i) := by
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases he : p.ε i
  · rw [ha i he]; simp [onePlusMulXZpow]
  · exact apply_zpow_eq_C_mul_onePlusMulXZpow p.τ p.T (x i) i (hx i he) (by simpa [he] using hT i) (a i)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
