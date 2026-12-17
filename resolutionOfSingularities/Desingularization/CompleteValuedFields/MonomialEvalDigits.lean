import Desingularization.CompleteValuedFields.GaussField
import Desingularization.CompleteValuedFields.SeparableZerosDefs
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {E : Type u} [NormedField E] {j p : ℕ}

noncomputable def monomialEval (u : Fin j → E) {q : ℕ} (I : Fin j → Fin q) : E := ∏ m, u m ^ (I m : ℕ)

def digitEquiv (p N : ℕ) (j : ℕ) [hp : Fact p.Prime] :
    (Fin j → Fin (p ^ N)) × (Fin j → Fin p) ≃ (Fin j → Fin (p ^ (N + 1))) where
  toFun x m := ⟨x.2 m + p * x.1 m, by
    have h1 := (x.2 m).2; have h2 := (x.1 m).2
    have : (x.1 m : ℕ) + 1 ≤ p ^ N := h2
    calc (x.2 m : ℕ) + p * x.1 m < p + p * x.1 m := by omega
      _ = p * ((x.1 m : ℕ) + 1) := by ring
      _ ≤ p * p ^ N := Nat.mul_le_mul_left _ this
      _ = p ^ (N + 1) := by ring⟩
  invFun K := (fun m => ⟨K m / p, by
      rw [Nat.div_lt_iff_lt_mul hp.out.pos, ← pow_succ]; exact (K m).2⟩,
    fun m => ⟨K m % p, Nat.mod_lt _ hp.out.pos⟩)
  left_inv x := by
    have hp0 := hp.out.pos
    ext m
    · simp only; rw [Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (x.2 m).2, zero_add]
    · simp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x.2 m).2]
  right_inv K := by
    ext m; simp only; exact Nat.mod_add_div _ _

lemma digitEquiv_val [Fact p.Prime] (N : ℕ) (J : Fin j → Fin (p ^ N)) (I : Fin j → Fin p) (m : Fin j) :
    ((digitEquiv p N j (J, I) m : Fin (p ^ (N + 1))) : ℕ) = I m + p * J m := rfl

lemma monomialEval_digitEquiv [Fact p.Prime] (u : Fin j → E) (N : ℕ) (J : Fin j → Fin (p ^ N)) (I : Fin j → Fin p) :
    monomialEval u (digitEquiv p N j (J, I)) = monomialEval u I * monomialEval u J ^ p := by
  simp only [monomialEval, digitEquiv_val, pow_add, pow_mul', Finset.prod_mul_distrib, Finset.prod_pow]

variable [Fact p.Prime] [CharP E p]

lemma sum_monomialEval_mul_pow_succ_eq (u : Fin j → E) (N : ℕ) (c : (Fin j → Fin (p ^ (N + 1))) → E) :
    ∑ K, monomialEval u K * c K ^ p ^ (N + 1) =
      ∑ I : Fin j → Fin p, monomialEval u I * (∑ J, monomialEval u J * c (digitEquiv p N j (J, I)) ^ p ^ N) ^ p := by
  rw [← (digitEquiv p N j).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [monomialEval_digitEquiv, mul_pow, ← pow_mul, ← pow_succ]
  ring

lemma eq_zero_of_sum_monomialEval_mul_pow_eq_zero {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (a : (Fin j → Fin p) → E)
    (h0 : ∑ I, monomialEval u I * a I ^ p = 0) : a = 0 := by
  funext J
  have h := (hu.2 a J).1
  simp only [monomialEval] at h0
  rw [h0, norm_zero] at h
  have : ‖a J‖ ^ p = 0 := le_antisymm h (by positivity)
  exact norm_eq_zero.mp (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this)

lemma monomialEval_eq_one_of_pow_zero (u : Fin j → E) (K : Fin j → Fin (p ^ 0)) : monomialEval u K = 1 := by
  unfold monomialEval
  refine Finset.prod_eq_one fun m _ => ?_
  have : (K m : ℕ) = 0 := by have := (K m).2; simp at this; omega
  rw [this, pow_zero]

lemma sum_monomialEval_mul_pow_zero_eq (u : Fin j → E) (c : (Fin j → Fin (p ^ 0)) → E) (K0 : Fin j → Fin (p ^ 0)) :
    ∑ K, monomialEval u K * c K ^ p ^ 0 = c K0 := by
  have hall : ∀ K K' : Fin j → Fin (p ^ 0), K = K' := by
    intro K K'; funext m; ext; have := (K m).2; have := (K' m).2; simp at *; omega
  rw [Finset.sum_eq_single K0 (fun K _ hK => absurd (hall K K0) hK)
    (fun h => absurd (Finset.mem_univ _) h), monomialEval_eq_one_of_pow_zero]
  simp

lemma exists_eq_sum_monomialEval_mul_pow_pow {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (N : ℕ) (x : E) :
    ∃ b : (Fin j → Fin (p ^ N)) → E, x = ∑ K, monomialEval u K * b K ^ p ^ N ∧
      ∀ K, ‖b K‖ ^ p ^ N ≤ ‖x‖ := by
  induction N generalizing x with
  | zero =>
    refine ⟨fun _ => x, ?_, fun K => by simp⟩
    rw [sum_monomialEval_mul_pow_zero_eq u _ (fun _ => ⟨0, by simp⟩)]
  | succ N ih =>
    obtain ⟨a, ha⟩ := hu.1 x
    have hab : ∀ I, ‖a I‖ ^ p ≤ ‖x‖ := fun I => by
      have := (hu.2 a I).1; rwa [← ha] at this
    choose b hb hbn using fun I => ih (a I)
    refine ⟨fun K => b ((digitEquiv p N j).symm K).2 ((digitEquiv p N j).symm K).1, ?_, fun K => ?_⟩
    · rw [sum_monomialEval_mul_pow_succ_eq]
      simp only [Equiv.symm_apply_apply]
      rw [ha]; refine Finset.sum_congr rfl fun I _ => ?_
      rw [← hb I]; rfl
    · have e1 : ∀ y : ℝ, y ^ p ^ (N + 1) = (y ^ p ^ N) ^ p := fun y => by rw [pow_succ, pow_mul]
      rw [e1]
      exact (pow_le_pow_left₀ (by positivity) (hbn _ _) p).trans (hab _)

lemma eq_zero_of_sum_monomialEval_mul_pow_pow_eq_zero {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (N : ℕ) (c : (Fin j → Fin (p ^ N)) → E)
    (h0 : ∑ K, monomialEval u K * c K ^ p ^ N = 0) : c = 0 := by
  induction N with
  | zero =>
    funext K0; rw [sum_monomialEval_mul_pow_zero_eq u c K0] at h0; simpa using h0
  | succ N ih =>
    rw [sum_monomialEval_mul_pow_succ_eq] at h0
    have h1 := eq_zero_of_sum_monomialEval_mul_pow_eq_zero hu _ h0
    funext K
    have h2 := ih (fun J => c (digitEquiv p N j (J, ((digitEquiv p N j).symm K).2)))
      (congrFun h1 ((digitEquiv p N j).symm K).2)
    have h3 := congrFun h2 ((digitEquiv p N j).symm K).1
    simpa using h3

lemma eq_of_sum_monomialEval_mul_pow_pow_eq {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (N : ℕ) (b b' : (Fin j → Fin (p ^ N)) → E)
    (h : ∑ K, monomialEval u K * b K ^ p ^ N = ∑ K, monomialEval u K * b' K ^ p ^ N) : b = b' := by
  have := eq_zero_of_sum_monomialEval_mul_pow_pow_eq_zero hu N (b - b') (by
    simp only [Pi.sub_apply, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp this

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents
