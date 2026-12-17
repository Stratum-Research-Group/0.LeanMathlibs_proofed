import Desingularization.LogResolution.ContractionFlows.InfiniteZeroSet
open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def powModCoeff (F : Polynomial P) : ℕ → ℕ → Polynomial P
  | 0, a => if a = 0 then 1 else 0
  | n + 1, a => (if a = 0 then 0 else powModCoeff F n (a - 1)) + powModCoeff F n (F.natDegree - 1) *
      ((if a = 0 then Polynomial.C F.leadingCoeff⁻¹ * X else 0) - Polynomial.C (F.leadingCoeff⁻¹ * F.coeff a))

lemma pow_eq_sum_eval_powModCoeff_mul_pow (F : Polynomial P) {e' : ℕ} (he : F.natDegree = e' + 1) (n : ℕ) (t : P) :
    t ^ n = ∑ a ∈ Finset.range (e' + 1), (powModCoeff F n a).eval (F.eval t) * t ^ a := by
  have hlc : F.leadingCoeff ≠ 0 := by
    intro h; rw [leadingCoeff_eq_zero] at h; rw [h, natDegree_zero] at he; omega
  set b := F.eval t with hbdef
  have hb : b = ∑ a ∈ Finset.range (e' + 1), F.coeff a * t ^ a + F.leadingCoeff * t ^ (e' + 1) := by
    rw [hbdef, eval_eq_sum_range, he, Finset.sum_range_succ, leadingCoeff, he]
  have key : ∑ a ∈ Finset.range (e' + 1),
      ((if a = 0 then Polynomial.C F.leadingCoeff⁻¹ * X else 0) - Polynomial.C (F.leadingCoeff⁻¹ * F.coeff a)).eval b * t ^ a
      = t ^ (e' + 1) := by
    simp only [eval_sub, eval_C, apply_ite (eval b), eval_mul, eval_X, eval_zero, sub_mul,
      Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single 0 (fun a _ ha => by rw [if_neg ha, zero_mul])
      (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h), if_pos rfl, pow_zero, mul_one, hb]
    simp only [mul_assoc, ← Finset.mul_sum]
    field_simp
    ring
  induction n with
  | zero =>
    rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [powModCoeff, ha])
      (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h)]
    simp [powModCoeff]
  | succ n ih =>
    have he1 : F.natDegree - 1 = e' := by omega
    have hS1 : ∑ a ∈ Finset.range (e' + 1), (if a = 0 then 0 else powModCoeff F n (a - 1)).eval b * t ^ a =
        ∑ a ∈ Finset.range e', (powModCoeff F n a).eval b * t ^ (a + 1) := by
      rw [Finset.sum_range_succ']; simp
    have hS2 : ∑ a ∈ Finset.range (e' + 1), (powModCoeff F n (F.natDegree - 1) *
        ((if a = 0 then Polynomial.C F.leadingCoeff⁻¹ * X else 0) -
          Polynomial.C (F.leadingCoeff⁻¹ * F.coeff a))).eval b * t ^ a =
        (powModCoeff F n e').eval b * t ^ (e' + 1) := by
      rw [he1, ← key, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [eval_mul]; ring
    simp only [powModCoeff, eval_add, add_mul, Finset.sum_add_distrib]
    rw [hS1, hS2, pow_succ, ih, Finset.sum_mul, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · ring

def CoeffNormLeOneDegreeLe (n : ℕ) (p : Polynomial P) : Prop := ∀ j, ‖p.coeff j‖ ≤ 1 ∧ (n < j → p.coeff j = 0)

lemma coeffNormLeOneDegreeLe_add {n : ℕ} {p p' : Polynomial P} (hp : CoeffNormLeOneDegreeLe n p) (hp' : CoeffNormLeOneDegreeLe n p') : CoeffNormLeOneDegreeLe n (p + p') := fun j =>
  ⟨by rw [coeff_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hp j).1 (hp' j).1),
   fun h => by rw [coeff_add, (hp j).2 h, (hp' j).2 h, add_zero]⟩

lemma coeffNormLeOneDegreeLe_mono {n n' : ℕ} {p : Polynomial P} (hp : CoeffNormLeOneDegreeLe n p) (h : n ≤ n') : CoeffNormLeOneDegreeLe n' p := fun j =>
  ⟨(hp j).1, fun hj => (hp j).2 (by omega)⟩

lemma coeffNormLeOneDegreeLe_mul {n k : ℕ} {p c : Polynomial P} (hp : CoeffNormLeOneDegreeLe n p) (hc : CoeffNormLeOneDegreeLe k c) : CoeffNormLeOneDegreeLe (n + k) (p * c) := fun j => by
  rw [coeff_mul]
  refine ⟨IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_, fun hj => ?_⟩
  · rw [norm_mul]; exact mul_le_one₀ (hp x.1).1 (norm_nonneg _) (hc x.2).1
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : n < x.1
    · rw [(hp x.1).2 h1, zero_mul]
    · rw [(hc x.2).2 (by omega), mul_zero]

lemma coeffNormLeOneDegreeLe_zero (n : ℕ) : CoeffNormLeOneDegreeLe n (0 : Polynomial P) := fun j => by simp

lemma coeffNormLeOneDegreeLe_C {c : P} (hc : ‖c‖ ≤ 1) (n : ℕ) : CoeffNormLeOneDegreeLe n (Polynomial.C c) := fun j => by
  rw [coeff_C]; split_ifs with h
  · exact ⟨hc, fun hj => by omega⟩
  · simp

lemma coeffNormLeOneDegreeLe_X : CoeffNormLeOneDegreeLe 1 (X : Polynomial P) := fun j => by
  rw [coeff_X]; split_ifs with h
  · subst h; simp
  · simp

lemma coeffNormLeOneDegreeLe_powModCoeff (F : Polynomial P) (hlc : ‖F.leadingCoeff‖ = 1) (hc : ∀ j, ‖F.coeff j‖ ≤ 1) :
    ∀ n a, CoeffNormLeOneDegreeLe n (powModCoeff F n a) := by
  have hinv : ‖F.leadingCoeff⁻¹‖ = 1 := by rw [norm_inv, hlc, inv_one]
  intro n
  induction n with
  | zero =>
    intro a; simp only [powModCoeff]; split_ifs
    · simpa using coeffNormLeOneDegreeLe_C (P := P) (c := 1) (by simp) 0
    · exact coeffNormLeOneDegreeLe_zero 0
  | succ n ih =>
    intro a; simp only [powModCoeff]
    refine coeffNormLeOneDegreeLe_add ?_ ?_
    · split_ifs
      · exact coeffNormLeOneDegreeLe_zero _
      · exact coeffNormLeOneDegreeLe_mono (ih _) (Nat.le_succ n)
    · refine coeffNormLeOneDegreeLe_mul (ih _) ?_
      refine fun j => ?_
      have h1 : CoeffNormLeOneDegreeLe 1 ((if a = 0 then Polynomial.C F.leadingCoeff⁻¹ * X else 0) - Polynomial.C (F.leadingCoeff⁻¹ * F.coeff a)) := by
        rw [sub_eq_add_neg, ← Polynomial.C_neg]
        refine coeffNormLeOneDegreeLe_add ?_ (coeffNormLeOneDegreeLe_C (by rw [norm_neg, norm_mul, hinv, one_mul]; exact hc a) 1)
        split_ifs
        · simpa using coeffNormLeOneDegreeLe_mul (coeffNormLeOneDegreeLe_C (n := 0) hinv.le) coeffNormLeOneDegreeLe_X
        · exact coeffNormLeOneDegreeLe_zero 1
      exact h1 j

lemma norm_eval_le_one_of_coeffNormLeOneDegreeLe {p : Polynomial P} {n : ℕ} (hp : CoeffNormLeOneDegreeLe n p) {b : P} (hb : ‖b‖ ≤ 1) :
    ‖p.eval b‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]; exact mul_le_one₀ (hp i).1 (by positivity) (pow_le_one₀ (norm_nonneg _) hb)

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
