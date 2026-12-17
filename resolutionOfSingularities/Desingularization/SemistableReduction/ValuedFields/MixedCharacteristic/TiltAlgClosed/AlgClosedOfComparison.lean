import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltAlgClosed.ApproximateRoots
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
open Polynomial
open scoped NNReal
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltAlgClosed

theorem exists_bound {F : Type*} [Field F] (v : Valuation F ℝ≥0) (P : F[X]) :
    ∃ M : ℝ≥0, ∀ h, v h ≤ 1 → v (P.eval h) ≤ M := by
  refine ⟨(Finset.range (P.natDegree + 1)).sup (fun i => v (P.coeff i)), fun h hh => ?_⟩
  rw [eval_eq_sum_range]
  refine v.map_sum_le (fun i hi => ?_)
  rw [map_mul, map_pow]
  calc v (P.coeff i) * v h ^ i ≤ v (P.coeff i) * 1 := mul_le_mul' le_rfl (pow_le_one' hh _)
    _ = v (P.coeff i) := mul_one _
    _ ≤ _ := Finset.le_sup (f := fun i => v (P.coeff i)) hi

theorem cauchySeq_tail {F : Type*} [Field F] (v : Valuation F ℝ≥0) (a : ℕ → F) (N : ℕ) (ε : ℝ≥0)
    (hε : 0 < ε) (h : ∀ k ≥ N, v (a (k + 1) - a k) < ε) : ∀ m ≥ N, ∀ n ≥ N, v (a m - a n) < ε := by
  have h1 : ∀ n ≥ N, v (a n - a N) < ε := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => simpa using hε
    | succ k hk ih =>
      have e : a (k + 1) - a N = (a (k + 1) - a k) + (a k - a N) := by ring
      rw [e]
      exact v.map_add_lt (h k hk) ih
  intro m hm n hn
  have e : a m - a n = (a m - a N) - (a n - a N) := by ring
  rw [e]
  exact v.map_sub_lt (h1 m hm) (h1 n hn)

theorem exists_pow_mul_lt (t C ε : ℝ≥0) (ht : t < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, t ^ k * C < ε := by
  have hC : 0 < C + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) ht
  refine ⟨N, fun k hk => ?_⟩
  calc t ^ k * C ≤ t ^ N * (C + 1) :=
        mul_le_mul' (pow_le_pow_of_le_one zero_le ht.le hk) (le_add_of_nonneg_right zero_le)
    _ < ε := (lt_div_iff₀ hC).1 hN

theorem eval_eq_zero_of_tendsto {F : Type*} [Field F] (v : Valuation F ℝ≥0) (Q : F[X]) (a : ℕ → F)
    (b : F) (hb : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, v (a n - b) < ε)
    (hQ : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, v (Q.eval (a n)) < ε) : Q.eval b = 0 := by
  by_contra hne
  have hε : 0 < v (Q.eval b) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hne)
  obtain ⟨M, hM⟩ := exists_bound v (divX (taylor b Q))
  have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  obtain ⟨N₁, hN₁⟩ := hb (min 1 (v (Q.eval b) / (M + 1))) (lt_min zero_lt_one (div_pos hε hM1))
  obtain ⟨N₂, hN₂⟩ := hQ _ hε
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  set x := a (max N₁ N₂) with hx
  have e : Q.eval x = (divX (taylor b Q)).eval (x - b) * (x - b) + Q.eval b := by
    have e1 : (taylor b Q).eval (x - b) = Q.eval x := by rw [taylor_eval, sub_add_cancel]
    rw [← e1]
    conv_lhs => rw [← divX_mul_X_add (taylor b Q)]
    rw [eval_add, eval_mul, eval_X, eval_C, taylor_coeff_zero]
  have h3 : v ((divX (taylor b Q)).eval (x - b) * (x - b)) < v (Q.eval b) := by
    rw [map_mul]
    calc v ((divX (taylor b Q)).eval (x - b)) * v (x - b)
        ≤ (M + 1) * v (x - b) :=
          mul_le_mul' ((hM _ (h1.le.trans (min_le_left _ _))).trans
            (le_add_of_nonneg_right zero_le)) le_rfl
      _ < (M + 1) * (v (Q.eval b) / (M + 1)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 (min_le_right _ _)) hM1
      _ = v (Q.eval b) := mul_div_cancel₀ _ hM1.ne'
  have e2 : Q.eval b = Q.eval x - (divX (taylor b Q)).eval (x - b) * (x - b) := by
    rw [e]; ring
  exact absurd (v.map_sub_lt h2 h3) (by rw [← e2]; exact lt_irrefl _)

variable {F Ω OF OΩ A : Type*} [Field F] [Field Ω] [CommRing OF] [CommRing OΩ] [CommRing A]
  [Algebra OF F] [Algebra OΩ Ω] {vF : Valuation F ℝ≥0} {w : Valuation Ω ℝ≥0}

theorem exists_root_of_comparison [IsAlgClosed Ω] (hcomp : PositiveCharacteristic.IsCompleteValuation vF)
    (hOF : vF.Integers OF) (hOΩ : w.Integers OΩ)
    (f : OF →+* A) (g : OΩ →+* A) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ϖ : F) (hϖ : vF ϖ < 1) (hker : ∀ x, f x = 0 → vF (algebraMap OF F x) ≤ vF ϖ)
    (hnil : ∀ x, w (algebraMap OΩ Ω x) < 1 → IsNilpotent (g x))
    (hroot : ∀ d : ℕ, 1 ≤ d → ∀ x : F, ∃ γ : F, vF γ ^ d = vF x)
    (Q : F[X]) (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) : ∃ x, Q.eval x = 0 := by
  choose step hs1 hs2 using exists_closer_approx_root hOF hOΩ f g hf hg ϖ hϖ hker hnil hroot Q hQ hd
  have ha1 : ∀ k, vF (Q.eval (step^[k] 0)) ≤ vF ϖ ^ k * vF (Q.eval 0) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hs1 _).trans (mul_le_mul' le_rfl ih)
  have hQ0 : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, vF (Q.eval (step^[n] 0)) < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_mul_lt (vF ϖ) (vF (Q.eval 0)) ε hϖ hε
    exact ⟨N, fun n hn => lt_of_le_of_lt (ha1 n) (hN n hn)⟩
  obtain ⟨b, hb⟩ := hcomp (fun k => step^[k] 0) (fun ε hε => by
    obtain ⟨N, hN⟩ := hQ0 (ε ^ Q.natDegree) (pow_pos hε _)
    refine ⟨N, cauchySeq_tail vF _ N ε hε (fun k hk => ?_)⟩
    refine lt_of_pow_lt_pow_left₀ Q.natDegree zero_le ?_
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_lt (hs2 _) (hN k hk))
  exact ⟨b, eval_eq_zero_of_tendsto vF Q _ b hb hQ0⟩

theorem isAlgClosed_of_comparison [IsAlgClosed Ω] (hcomp : PositiveCharacteristic.IsCompleteValuation vF)
    (hOF : vF.Integers OF) (hOΩ : w.Integers OΩ)
    (f : OF →+* A) (g : OΩ →+* A) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ϖ : F) (hϖ : vF ϖ < 1) (hker : ∀ x, f x = 0 → vF (algebraMap OF F x) ≤ vF ϖ)
    (hnil : ∀ x, w (algebraMap OΩ Ω x) < 1 → IsNilpotent (g x))
    (hroot : ∀ d : ℕ, 1 ≤ d → ∀ x : F, ∃ γ : F, vF γ ^ d = vF x) : IsAlgClosed F :=
  IsAlgClosed.of_exists_root F (fun Q hQ hirr =>
    exists_root_of_comparison hcomp hOF hOΩ f g hf hg ϖ hϖ hker hnil hroot Q hQ
      (Nat.one_le_iff_ne_zero.2 hirr.natDegree_pos.ne'))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltAlgClosed
