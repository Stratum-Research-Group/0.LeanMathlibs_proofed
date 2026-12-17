import Mathlib
import Foliation.CodimOne.ClosedForms.SemisimplePartOnSubmodule

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries Polynomial

namespace Foliation.CodimOne.ClosedForms

theorem exists_dvd_X_mul_of_squarefree {K : Type*} [Field K] (p : K[X]) (hp : Squarefree p) :
    ∃ q : K[X], q.coeff 0 = 1 ∧ p ∣ Polynomial.X * q := by
  by_cases h0 : p.coeff 0 = 0
  · obtain ⟨r, rfl⟩ := Polynomial.X_dvd_iff.2 h0
    have hr : r.coeff 0 ≠ 0 := by
      intro hr
      obtain ⟨t, rfl⟩ := Polynomial.X_dvd_iff.2 hr
      exact not_isUnit_X (hp Polynomial.X ⟨t, by ring⟩)
    refine ⟨Polynomial.C (r.coeff 0)⁻¹ * r, by rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hr],
      ⟨Polynomial.C (r.coeff 0)⁻¹, by ring⟩⟩
  · exact ⟨Polynomial.C (p.coeff 0)⁻¹ * p, by rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ h0],
      ⟨Polynomial.X * Polynomial.C (p.coeff 0)⁻¹, by ring⟩⟩

theorem commute_aeval_right_of_commute {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] (a b : A) (h : Commute a b)
    (p : K[X]) : Commute a (Polynomial.aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add]; exact hp.add_right hq
  | monomial n c => rw [aeval_monomial]; exact (Algebra.commute_algebraMap_left c a).symm.mul_right (h.pow_right n)

section WZ

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

local notation "𝓡" => MvPowerSeries σ K
local notation "𝓓" => Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)
local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries σ K)

theorem commute_ad_of_lie_eq_zero (A B : 𝓓) (h : ⁅A, B⁆ = 0) : Commute (LieAlgebra.ad K 𝓓 A) (LieAlgebra.ad K 𝓓 B) := by
  refine LinearMap.ext fun Y => ?_
  simp only [Module.End.mul_apply, LieAlgebra.ad_apply]
  rw [leibniz_lie, h, zero_lie, zero_add]

variable {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))}

theorem aeval_ad_mem_maximalIdeal_pow_smul (S : 𝓓) (hS : IsAdicSemisimpleOnSubmodule TT S) (n : ℕ) (p : K[X]) (Y : 𝓓)
    (hY : Y ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓)) : Polynomial.aeval (LieAlgebra.ad K 𝓓 S) p Y ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓) :=
  SemisimplePartDerivation.aeval_mem_of_mapsTo _ ((𝔪 ^ n • TT : Submodule 𝓡 𝓓).restrictScalars K)
    (fun Y hY => by rw [LieAlgebra.ad_apply]; exact hS.1 n Y hY) p Y hY

theorem aeval_ad_mem_submodule (S : 𝓓) (hS : IsAdicSemisimpleOnSubmodule TT S) (p : K[X]) (Y : 𝓓) (hY : Y ∈ TT) :
    Polynomial.aeval (LieAlgebra.ad K 𝓓 S) p Y ∈ TT := by
  have := aeval_ad_mem_maximalIdeal_pow_smul S hS 0 p Y (by rwa [maximalIdeal_pow_zero_smul]); rwa [maximalIdeal_pow_zero_smul] at this

theorem exists_correction_lie_mem_pow_succ {m : ℕ} (S : Fin m → 𝓓) (hS : ∀ i, IsAdicSemisimpleOnSubmodule TT (S i)) (hcomm : ∀ i k, ⁅S i, S k⁆ = 0)
    (n : ℕ) (i : Fin m) (y : 𝓓) (hyT : y ∈ TT) (hy : ∀ k, ⁅S k, y⁆ ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓)) :
    ∃ y' : 𝓓, y' ∈ TT ∧ y' - y ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓) ∧
      ⁅S i, y'⁆ ∈ (𝔪 ^ (n + 1) • TT : Submodule 𝓡 𝓓) ∧ (∀ k, ⁅S k, y'⁆ ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓)) ∧
      ∀ k, ⁅S k, y⁆ ∈ (𝔪 ^ (n + 1) • TT : Submodule 𝓡 𝓓) → ⁅S k, y'⁆ ∈ (𝔪 ^ (n + 1) • TT : Submodule 𝓡 𝓓) := by
  obtain ⟨p, hp, hpT⟩ := (hS i).2.1 (n + 1)
  obtain ⟨q, hq0, s, hs⟩ := exists_dvd_X_mul_of_squarefree p hp
  obtain ⟨h, hh⟩ : Polynomial.X ∣ 1 - q := Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, hq0, sub_self])
  set T := LieAlgebra.ad K 𝓓 (S i) with hT
  have hcomT : ∀ k, Commute (LieAlgebra.ad K 𝓓 (S k)) (Polynomial.aeval T q) := fun k =>
    commute_aeval_right_of_commute _ _ (commute_ad_of_lie_eq_zero _ _ (hcomm k i)) q
  refine ⟨Polynomial.aeval T q y, aeval_ad_mem_submodule _ (hS i) q y hyT, ?_, ?_, ?_, ?_⟩
  · have e : y - Polynomial.aeval T q y = Polynomial.aeval T h (T y) := by
      have : y - Polynomial.aeval T q y = Polynomial.aeval T (1 - q) y := by rw [_root_.map_sub, _root_.map_one]; rfl
      rw [this, hh, mul_comm, _root_.map_mul, Module.End.mul_apply, aeval_X]
    rw [← neg_sub, e]
    exact neg_mem (aeval_ad_mem_maximalIdeal_pow_smul _ (hS i) n h _ (by rw [hT, LieAlgebra.ad_apply]; exact hy i))
  · have e : ⁅S i, Polynomial.aeval T q y⁆ = Polynomial.aeval T s (Polynomial.aeval T p y) := by
      have : ⁅S i, Polynomial.aeval T q y⁆ = Polynomial.aeval T (Polynomial.X * q) y := by
        rw [_root_.map_mul, aeval_X, Module.End.mul_apply, hT, LieAlgebra.ad_apply]
      rw [this, hs, mul_comm, _root_.map_mul, Module.End.mul_apply]
    rw [e]; exact aeval_ad_mem_maximalIdeal_pow_smul _ (hS i) (n + 1) s _ (hpT y hyT)
  · intro k
    have e : ⁅S k, Polynomial.aeval T q y⁆ = Polynomial.aeval T q ⁅S k, y⁆ := by
      have := LinearMap.congr_fun (hcomT k).eq y
      simpa only [Module.End.mul_apply, LieAlgebra.ad_apply] using this
    rw [e]; exact aeval_ad_mem_maximalIdeal_pow_smul _ (hS i) n q _ (hy k)
  · intro k hk
    have e : ⁅S k, Polynomial.aeval T q y⁆ = Polynomial.aeval T q ⁅S k, y⁆ := by
      have := LinearMap.congr_fun (hcomT k).eq y
      simpa only [Module.End.mul_apply, LieAlgebra.ad_apply] using this
    rw [e]; exact aeval_ad_mem_maximalIdeal_pow_smul _ (hS i) (n + 1) q _ hk

theorem exists_correction_lie_mem_pow_succ_of_finset {m : ℕ} (S : Fin m → 𝓓) (hS : ∀ i, IsAdicSemisimpleOnSubmodule TT (S i)) (hcomm : ∀ i k, ⁅S i, S k⁆ = 0)
    (n : ℕ) (y : 𝓓) (hyT : y ∈ TT) (hy : ∀ k, ⁅S k, y⁆ ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓)) (s : Finset (Fin m)) :
    ∃ y' : 𝓓, y' ∈ TT ∧ y' - y ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓) ∧ (∀ k, ⁅S k, y'⁆ ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓)) ∧
      ∀ k ∈ s, ⁅S k, y'⁆ ∈ (𝔪 ^ (n + 1) • TT : Submodule 𝓡 𝓓) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨y, hyT, by simp, hy, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | insert a s ha ih =>
    obtain ⟨y1, hy1T, hy1, hy1n, hy1s⟩ := ih
    obtain ⟨y2, hy2T, hy2, hy2a, hy2n, hy2s⟩ := exists_correction_lie_mem_pow_succ S hS hcomm n a y1 hy1T hy1n
    refine ⟨y2, hy2T, ?_, hy2n, fun k hk => ?_⟩
    · have : y2 - y = (y2 - y1) + (y1 - y) := by abel
      rw [this]; exact add_mem hy2 hy1
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hy2a
      · exact hy2s k (hy1s k hk)

theorem maximalIdeal_pow_succ_smul_le (n : ℕ) : (𝔪 ^ (n + 1) • TT : Submodule 𝓡 𝓓) ≤ 𝔪 ^ n • TT :=
  Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ n)) le_rfl

theorem exists_lie_eq_zero_lift {ι : Type*} [Fintype ι] {b : ι → 𝓓} (hb : IsBasisOfDerivationSubmodule K TT b) {m : ℕ} (S : Fin m → 𝓓)
    (hS : ∀ i, IsAdicSemisimpleOnSubmodule TT (S i)) (hcomm : ∀ i k, ⁅S i, S k⁆ = 0) (y₀ : 𝓓) (hy₀ : y₀ ∈ TT) :
    ∃ Y : 𝓓, Y ∈ TT ∧ (∀ i, ⁅S i, Y⁆ = 0) ∧ Y - y₀ ∈ (𝔪 • TT : Submodule 𝓡 𝓓) := by
  let P : ℕ → 𝓓 → Prop := fun n y => y ∈ TT ∧ ∀ k, ⁅S k, y⁆ ∈ (𝔪 ^ (n + 1) • TT : Submodule 𝓡 𝓓)
  have hstep : ∀ n, ∀ y : {y // P n y}, ∃ y' : {y // P (n + 1) y},
      y'.1 - y.1 ∈ (𝔪 ^ (n + 1) • TT : Submodule 𝓡 𝓓) := by
    intro n y
    obtain ⟨y', h1, h2, h3, h4⟩ := exists_correction_lie_mem_pow_succ_of_finset S hS hcomm (n + 1) y.1 y.2.1 y.2.2 Finset.univ
    exact ⟨⟨y', h1, fun k => h4 k (Finset.mem_univ k)⟩, h2⟩
  choose F hF using hstep
  have h0 : P 0 y₀ := ⟨hy₀, fun k => by rw [zero_add, pow_one]; exact (hS k).2.2 y₀ hy₀⟩
  let seq : (n : ℕ) → {y // P n y} := fun n => Nat.rec (motive := fun n => {y // P n y}) ⟨y₀, h0⟩ F n
  have hseq : ∀ n, seq (n + 1) = F n (seq n) := fun n => rfl
  obtain ⟨Y, hYT, hY⟩ := Foliation.CodimOne.ClosedForms.exists_limit_mem_of_sub_mem_maximalIdeal_pow_smul hb (fun n => (seq n).1) (fun n => (seq n).2.1)
    (fun n => by rw [hseq]; exact maximalIdeal_pow_succ_smul_le n (hF n (seq n)))
  refine ⟨Y, hYT, fun i => ?_, ?_⟩
  · apply Foliation.CodimOne.ClosedForms.eq_zero_of_forall_mem_maximalIdeal_pow_smul (TT := TT)
    intro n
    have : ⁅S i, Y⁆ = ⁅S i, Y - (seq n).1⁆ + ⁅S i, (seq n).1⁆ := by rw [lie_sub]; abel
    rw [this]
    exact add_mem ((hS i).1 n _ (hY n)) (maximalIdeal_pow_succ_smul_le n ((seq n).2.2 i))
  · have h1 : Y - y₀ = (Y - (seq 1).1) + ((seq 1).1 - (seq 0).1) := by
      have : (seq 0).1 = y₀ := rfl
      rw [this]; abel
    have h2 : (seq 1).1 - (seq 0).1 ∈ (𝔪 ^ (0 + 1) • TT : Submodule 𝓡 𝓓) := hF 0 (seq 0)
    rw [h1]
    have := add_mem (hY 1) h2
    simpa using this

end WZ

end Foliation.CodimOne.ClosedForms
