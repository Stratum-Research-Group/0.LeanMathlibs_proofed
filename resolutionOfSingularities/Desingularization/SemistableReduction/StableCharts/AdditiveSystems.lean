import Desingularization.SemistableReduction.StableCharts.MonomialActionExtensions
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace StableToricRefinement
namespace ConjugationFamilies
namespace AdditiveSystems

def additiveSystemEval {R : Type u} [CommRing R] (p D : ℕ) {e : ℕ} (A : Fin e → Fin e → ℕ → R) (x : Fin e → R)
    (l : Fin e) : R :=
  ∑ j, ∑ i ∈ Finset.range (D + 1), A l j i * x j ^ p ^ i

def AdditiveSystemsSolvable (p : ℕ) (F : Type u) [Field F] : Prop := ∀ (e D : ℕ) (A : Fin e → Fin e → ℕ → F),
  (Matrix.of fun l j => A l j D).det ≠ 0 → ∀ y : Fin e → F, ∃ x : Fin e → F, ∀ l, additiveSystemEval p D A x l = y l

theorem additiveSystemEval_sub {R : Type u} [CommRing R] (p D : ℕ) [Fact p.Prime] [CharP R p] {e : ℕ}
    (A : Fin e → Fin e → ℕ → R) (x y : Fin e → R) (l : Fin e) :
    additiveSystemEval p D A (x - y) l = additiveSystemEval p D A x l - additiveSystemEval p D A y l := by
  unfold additiveSystemEval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, sub_pow_char_pow, mul_sub]

section
variable {Ω : Type u} [NormedField Ω]

theorem evalAdditiveSystem_eq_sum_inl_add_sum_inr (p D : ℕ) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (hD : ∀ j, (ψ j).natDegree ≤ D)
    (c : Ω → Ω) (hc : c 0 = 0) (s s' : Fin e → Ω) :
    evalAdditiveSystem p ψ c s s' = (∑ j, ∑ i ∈ Finset.range (D + 1), c ((ψ (Sum.inl j)).coeff i) * s j ^ p ^ i) +
      ∑ j, ∑ i ∈ Finset.range (D + 1), c ((ψ (Sum.inr j)).coeff i) * s' j ^ p ^ i := by
  unfold evalAdditiveSystem
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.sum_over_range' _ (fun n => by simp [hc]) (D + 1) (Nat.lt_succ_of_le (hD _))]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.sum_over_range' _ (fun n => by simp [hc]) (D + 1) (Nat.lt_succ_of_le (hD _))]
    rfl

variable [IsUltrametricDist Ω]

theorem norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB h

theorem norm_sum_lt_of_forall_norm_lt {ι : Type*} (s : Finset ι) (f : ι → Ω) {B : ℝ} (hB : 0 < B) (h : ∀ i ∈ s, ‖f i‖ < B) :
    ‖∑ i ∈ s, f i‖ < B := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simpa using hB) ?_
  intro a s ha ih h
  rw [Finset.sum_insert ha]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_det_le_one_of_norm_entry_le_one {e : ℕ} (M : Matrix (Fin e) (Fin e) Ω) (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine norm_sum_le_of_forall_norm_le _ _ zero_le_one fun σ _ => ?_
  rw [norm_mul]
  have h1 : ‖((Equiv.Perm.sign σ : ℤ) : Ω)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h2 : ‖∏ i, M (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hM _ _
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem exists_norm_le_norm_mulVec_of_norm_det_eq_one {e : ℕ} (M : Matrix (Fin e) (Fin e) Ω) (hM : ∀ i j, ‖M i j‖ ≤ 1) (hd : ‖M.det‖ = 1)
    (w : Fin e → Ω) (j : Fin e) : ∃ l, ‖w j‖ ≤ ‖M.mulVec w l‖ := by
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => ‖M.mulVec w l‖) ⟨j, Finset.mem_univ _⟩
  refine ⟨l, ?_⟩
  have key : (M.adjugate).mulVec (M.mulVec w) = M.det • w := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e1 : ‖w j‖ = ‖(M.adjugate).mulVec (M.mulVec w) j‖ := by
    rw [key, Pi.smul_apply, smul_eq_mul, norm_mul, hd, one_mul]
  rw [e1, show (M.adjugate).mulVec (M.mulVec w) j = ∑ m, M.adjugate j m * M.mulVec w m from rfl]
  refine norm_sum_le_of_forall_norm_le _ _ (norm_nonneg _) fun m _ => ?_
  rw [norm_mul]
  have ha : ‖M.adjugate j m‖ ≤ 1 := by
    rw [Matrix.adjugate_apply]
    refine norm_det_le_one_of_norm_entry_le_one _ fun a b => ?_
    by_cases h : a = m
    · subst h; rw [Matrix.updateRow_self]
      by_cases hb : b = j
      · subst hb; simp
      · simp [hb]
    · rw [Matrix.updateRow_ne h]; exact hM a b
  calc ‖M.adjugate j m‖ * ‖M.mulVec w m‖ ≤ 1 * ‖M.mulVec w l‖ :=
        mul_le_mul ha (hl m (Finset.mem_univ _)) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem norm_lt_of_norm_additiveSystemEval_lt {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (p D : ℕ) (hp : 2 ≤ p) {e : ℕ}
    (A : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (hdet : ‖(Matrix.of fun l j => A l j D).det‖ = 1) {ρ : ℝ} (hρ : 1 < ρ) (δ : Fin e → Ω)
    (hδ : ∀ l, ‖additiveSystemEval p D A δ l‖ < ρ ^ p ^ D) : ∀ j, ‖δ j‖ < ρ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0⟩ := hcon
  obtain ⟨jm, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun j => ‖δ j‖) ⟨j0, Finset.mem_univ _⟩
  have hm : ρ ≤ ‖δ jm‖ := hj0.trans (hjm j0 (Finset.mem_univ _))
  have hm1 : 1 < ‖δ jm‖ := lt_of_lt_of_le hρ hm
  let M : Matrix (Fin e) (Fin e) Ω := Matrix.of fun l j => A l j D
  let w : Fin e → Ω := fun j => δ j ^ p ^ D
  obtain ⟨l, hl⟩ := exists_norm_le_norm_mulVec_of_norm_det_eq_one M (fun i j => hA i j D) hdet w jm
  have hw : ‖w jm‖ = ‖δ jm‖ ^ p ^ D := norm_pow _ _
  have hsplit : additiveSystemEval p D A δ l = M.mulVec w l +
      ∑ j, ∑ i ∈ Finset.range D, A l j i * δ j ^ p ^ i := by
    unfold additiveSystemEval
    rw [show M.mulVec w l = ∑ j, A l j D * δ j ^ p ^ D from rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ, add_comm]
  have hpos : 0 < ‖δ jm‖ ^ p ^ D := pow_pos (zero_lt_one.trans hm1) _
  have hR : ‖∑ j, ∑ i ∈ Finset.range D, A l j i * δ j ^ p ^ i‖ < ‖δ jm‖ ^ p ^ D := by
    refine norm_sum_lt_of_forall_norm_lt _ _ hpos fun j _ => norm_sum_lt_of_forall_norm_lt _ _ hpos fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : p ^ i < p ^ D := Nat.pow_lt_pow_right hp (Finset.mem_range.mp hi)
    calc ‖A l j i‖ * ‖δ j‖ ^ p ^ i ≤ 1 * ‖δ jm‖ ^ p ^ i :=
          mul_le_mul (hA l j i) (pow_le_pow_left₀ (norm_nonneg _) (hjm j (Finset.mem_univ _)) _)
            (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = ‖δ jm‖ ^ p ^ i := one_mul _
      _ < ‖δ jm‖ ^ p ^ D := pow_lt_pow_right₀ hm1 hi'
  have hMw : ‖δ jm‖ ^ p ^ D ≤ ‖M.mulVec w l‖ := hw ▸ hl
  have hne : ‖M.mulVec w l‖ ≠ ‖∑ j, ∑ i ∈ Finset.range D, A l j i * δ j ^ p ^ i‖ :=
    (lt_of_lt_of_le hR hMw).ne'
  have heq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  have h1 : ‖M.mulVec w l‖ ≤ ‖additiveSystemEval p D A δ l‖ := by rw [hsplit, heq]; exact le_max_left _ _
  have h2 : ρ ^ p ^ D ≤ ‖δ jm‖ ^ p ^ D := pow_le_pow_left₀ (zero_le_one.trans hρ.le) hm _
  exact absurd (hδ l) (not_lt.mpr (h2.trans (hMw.trans h1)))

end

theorem additiveSystemEval_sub_coeffTable {R : Type u} [CommRing R] (p D : ℕ) {e : ℕ} (A A₀ : Fin e → Fin e → ℕ → R)
    (x : Fin e → R) (l : Fin e) :
    additiveSystemEval p D A x l - additiveSystemEval p D A₀ x l = additiveSystemEval p D (fun l j i => A l j i - A₀ l j i) x l := by
  unfold additiveSystemEval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem norm_additiveSystemEval_lt_of_norm_coeff_lt_one {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (p D : ℕ) {e : ℕ}
    (hp0 : 0 < p) (A : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ < 1) {ρ : ℝ} (hρ : 1 < ρ) (x : Fin e → Ω)
    (hx : ∀ j, ‖x j‖ ≤ ρ) (l : Fin e) : ‖additiveSystemEval p D A x l‖ < ρ ^ p ^ D := by
  have hpos : 0 < ρ ^ p ^ D := pow_pos (zero_lt_one.trans hρ) _
  refine norm_sum_lt_of_forall_norm_lt _ _ hpos fun j _ => norm_sum_lt_of_forall_norm_lt _ _ hpos fun i hi => ?_
  rw [norm_mul, norm_pow]
  have hle : ‖x j‖ ^ p ^ i ≤ ρ ^ p ^ D := by
      calc ‖x j‖ ^ p ^ i ≤ ρ ^ p ^ i := pow_le_pow_left₀ (norm_nonneg _) (hx j) _
        _ ≤ ρ ^ p ^ D := pow_le_pow_right₀ hρ.le (Nat.pow_le_pow_right hp0
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  calc ‖A l j i‖ * ‖x j‖ ^ p ^ i ≤ ‖A l j i‖ * ρ ^ p ^ D := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ < ρ ^ p ^ D := mul_lt_of_lt_one_left hpos (hA l j i)

theorem exists_additiveSystemEval_solution_near {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (p D : ℕ) [hp : Fact p.Prime]
    [CharP Ω p] (hsys : AdditiveSystemsSolvable p Ω) {e : ℕ} (A A₀ B B₀ : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (hdet : ‖(Matrix.of fun l j => A l j D).det‖ = 1) (hAA : ∀ l j i, ‖A l j i - A₀ l j i‖ < 1)
    (hBB : ∀ l j i, ‖B l j i - B₀ l j i‖ < 1) {ρ : ℝ} (hρ : 1 < ρ) (x z₀ : Fin e → Ω)
    (hx : ∀ j, ‖x j‖ ≤ ρ) (hz : ∀ j, ‖z₀ j‖ ≤ ρ) (h₀ : ∀ l, additiveSystemEval p D A₀ z₀ l + additiveSystemEval p D B₀ x l = 0) :
    ∃ z : Fin e → Ω, (∀ l, additiveSystemEval p D A z l + additiveSystemEval p D B x l = 0) ∧ ∀ j, ‖z₀ j - z j‖ < ρ := by
  have hd0 : (Matrix.of fun l j => A l j D).det ≠ 0 := by
    intro h; rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  obtain ⟨z, hzs⟩ := hsys e D A hd0 (fun l => -additiveSystemEval p D B x l)
  refine ⟨z, fun l => by rw [hzs l, neg_add_cancel], ?_⟩
  refine norm_lt_of_norm_additiveSystemEval_lt p D hp.out.two_le A hA hdet hρ (z₀ - z) fun l => ?_
  have e1 : additiveSystemEval p D A (z₀ - z) l = additiveSystemEval p D (fun l j i => A l j i - A₀ l j i) z₀ l +
      additiveSystemEval p D (fun l j i => B l j i - B₀ l j i) x l := by
    rw [additiveSystemEval_sub, hzs l, ← additiveSystemEval_sub_coeffTable, ← additiveSystemEval_sub_coeffTable]
    have := h₀ l
    linear_combination this
  rw [e1]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt (norm_additiveSystemEval_lt_of_norm_coeff_lt_one p D hp.out.pos _ hAA hρ z₀ hz l) (norm_additiveSystemEval_lt_of_norm_coeff_lt_one p D hp.out.pos _ hBB hρ x hx l))

end AdditiveSystems
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
