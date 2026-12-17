import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureOfIdeals
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnit_prod {R : Subalgebra k K} {s : Finset ℕ} {b : ℕ → K} (h : ∀ j ∈ s, Desingularization.LogRegularModels.IsUnitIn R (b j)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ j ∈ s, b j) := by
  refine ⟨Subalgebra.prod_mem R fun j hj => (h j hj).1,
    Finset.prod_ne_zero_iff.2 fun j hj => (h j hj).2.1, ?_⟩
  rw [← Finset.prod_inv_distrib]
  exact Subalgebra.prod_mem R fun j hj => (h j hj).2.2

theorem integralClosure_eq_span_of_isLocalizationOf (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} {I : Set K} (h : IsLocalizationOf A R) :
    Desingularization.LogRegularModels.integralClosureIdeal R I = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.integralClosureIdeal A I) := by
  refine Set.Subset.antisymm (fun f hf => ?_) ?_
  · obtain ⟨n, c, hn, hc, he⟩ := hf
    have hb : ∀ j, ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn R b ∧ b * c j ∈ Desingularization.LogRegularModels.spanIn A (I ^ j) := fun j => by
      have h' : c j ∈ Desingularization.LogRegularModels.spanIn R (I ^ j) := by
        have := hc j; rw [Submodule.span_pow] at this; exact this
      exact (hB.span_loc h).1 h'
    choose b hbA hbU hbc using hb
    set B := ∏ j ∈ Finset.range (n + 1), b j with hBdef
    have hBA : B ∈ A := Subalgebra.prod_mem A fun j _ => hbA j
    have hBU : Desingularization.LogRegularModels.IsUnitIn R B := isUnit_prod fun j _ => hbU j
    have hcB : ∀ j, 1 ≤ j → j ≤ n → B ^ j * c j ∈ (Submodule.span A I ^ j : Submodule A K) := by
      intro j h1 h2
      have hj : j ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
      have e : B ^ j * c j =
          (B ^ (j - 1) * ∏ l ∈ (Finset.range (n + 1)).erase j, b l) * (b j * c j) := by
        rw [show B ^ j = B ^ (j - 1) * B by rw [← pow_succ, Nat.sub_add_cancel h1]]
        rw [hBdef, ← Finset.mul_prod_erase _ b hj]
        ring
      rw [e, Submodule.span_pow]
      have hm : B ^ (j - 1) * ∏ l ∈ (Finset.range (n + 1)).erase j, b l ∈ A :=
        A.mul_mem (A.pow_mem hBA _) (Subalgebra.prod_mem A fun l _ => hbA l)
      exact Submodule.smul_mem _ (⟨_, hm⟩ : A) (hbc j)
    have hBf : B * f ∈ Desingularization.LogRegularModels.integralClosureIdeal A I := by
      refine ⟨n, fun j => if 1 ≤ j ∧ j ≤ n then B ^ j * c j else 0, hn, fun j => ?_, ?_⟩
      · dsimp only
        split_ifs with h0
        · exact hcB j h0.1 h0.2
        · exact Submodule.zero_mem _
      · have hs : ∑ i ∈ Finset.range n,
            (fun j => if 1 ≤ j ∧ j ≤ n then B ^ j * c j else 0) (n - i) * (B * f) ^ i
            = B ^ n * ∑ i ∈ Finset.range n, c (n - i) * f ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          dsimp only
          rw [if_pos ⟨by omega, by omega⟩, mul_pow]
          rw [show B ^ n = B ^ (n - i) * B ^ i by rw [← pow_add, Nat.sub_add_cancel hi'.le]]
          ring
        rw [hs, mul_pow, ← mul_add, he, mul_zero]
    have e : f = (⟨B⁻¹, hBU.2.2⟩ : R) • (B * f) := by
      rw [smul_eq_mul]; exact (inv_mul_cancel_left₀ hBU.2.1 f).symm
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hBf)
  · intro x hx
    rw [← (span_integralClosure_eq hB (R := R) (I := I)).1]
    exact Submodule.span_mono (integralClosure_subset_of_le_of_subset hB h.1 fun y hy =>
      (span_integralClosure_eq hB).2.2.1 (Submodule.subset_span hy)) hx

theorem isIdealSheaf_integralClosureIdeal_of_isIdealSheaf (hB : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) : Desingularization.LogRegularModels.IsCoherentIdeal W (integralClosureIdeal J) := by
  intro A hA hAW
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, hf0⟩, hJS⟩ := hJ A hA hAW
  have hN : IsNormal A := hA.2.2
  have hsub : Desingularization.LogRegularModels.integralClosureIdeal A S ⊆ A := fun x hx => (integralClosure_subset_radical_of_isNormal hB hN hSA hx).1
  obtain ⟨T, hTS, hTf, hTe⟩ := hB.fin_span (hB.chart hA).1 hsub
  have hTe' : (Submodule.span A T : Set K) = Submodule.span A (Desingularization.LogRegularModels.integralClosureIdeal A S) := hTe
  refine ⟨T, hTf, hTS.trans hsub, ?_, fun R hR => ?_⟩
  · by_contra hc
    push Not at hc
    have h0 : f0 ∈ Desingularization.LogRegularModels.spanIn A T := by
      rw [hTe, (span_integralClosure_eq hB).1]; exact (span_integralClosure_eq hB).2.2.1 (Submodule.subset_span hf0S)
    have h0' : f0 ∈ Submodule.span A T := h0
    rw [Submodule.span_eq_bot.2 hc] at h0'
    exact hf0 ((Submodule.mem_bot A).1 h0')
  · have hloc := (hB.spec_iff.1 hR).2
    show Desingularization.LogRegularModels.integralClosureIdeal R (J R) = Desingularization.LogRegularModels.spanIn R T
    rw [hJS R hR, (span_integralClosure_eq hB).2.1, integralClosure_eq_span_of_isLocalizationOf hB hloc]
    unfold Desingularization.LogRegularModels.spanIn
    rw [← span_coe_span_of_le hloc.1 (Desingularization.LogRegularModels.integralClosureIdeal A S), ← span_coe_span_of_le hloc.1 T, hTe']

theorem norm_pow {w : Desingularization.LogRegularModels.SeminormPoint k K} {x : K} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, norm_pow hx n, pow_succ]

theorem norm_neg {w : Desingularization.LogRegularModels.SeminormPoint k K} {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have hm : (-1 : K) ∈ w.R := neg_mem (one_mem _)
  have h1 : w.v (-1) = 1 := by
    have e := w.mul (-1) hm (-1) hm
    rw [neg_one_mul, neg_neg, w.one] at e
    nlinarith [w.nonneg (-1)]
  rw [neg_eq_neg_one_mul, w.mul _ hm _ hx, h1, one_mul]

theorem norm_sum_lt {w : Desingularization.LogRegularModels.SeminormPoint k K} {M : ℝ} (hM : 0 < M) (hv0 : w.v 0 = 0) {s : Finset ℕ} {F : ℕ → K}
    (h : ∀ i ∈ s, F i ∈ w.R ∧ w.v (F i) < M) : (∑ i ∈ s, F i) ∈ w.R ∧ w.v (∑ i ∈ s, F i) < M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [hv0, hM]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨add_mem h1.1 h2.1, lt_of_le_of_lt (w.add _ h1.1 _ h2.1) (max_lt h1.2 h2.2)⟩

theorem norm_le_pow_of_mem_span_pow {R : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (c : w.HasCenter R) {I : Set K} (hI : I ⊆ w.R) {t : ℝ}
    (ht : 0 ≤ t) (hv : ∀ g ∈ I, w.v g ≤ t) :
    ∀ j : ℕ, ∀ x ∈ (Submodule.span R I ^ j : Submodule R K), x ∈ w.R ∧ w.v x ≤ t ^ j := by
  have hv0 := toFun_zero c
  let B : ℕ → Submodule R K := fun j =>
    { carrier := {x | x ∈ w.R ∧ w.v x ≤ t ^ j}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, (w.add _ ha.1 _ hb.1).trans (max_le ha.2 hb.2)⟩
      zero_mem' := ⟨zero_mem _, by rw [hv0]; exact pow_nonneg ht j⟩
      smul_mem' := fun r x hx => by
        refine ⟨mul_mem (c.1 r.2) hx.1, ?_⟩
        show w.v ((r : K) * x) ≤ t ^ j
        rw [w.mul _ (c.1 r.2) _ hx.1]
        calc w.v r * w.v x ≤ 1 * w.v x := mul_le_mul_of_nonneg_right (c.2 _ r.2).1 (w.nonneg _)
          _ ≤ t ^ j := by rw [one_mul]; exact hx.2 }
  have h0 : (1 : Submodule R K) ≤ B 0 := fun x hx => by
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    exact ⟨c.1 r.2, by rw [pow_zero]; exact (c.2 _ r.2).1⟩
  have h1 : Submodule.span R I ≤ B 1 :=
    Submodule.span_le.2 fun x hx => ⟨hI hx, by rw [pow_one]; exact hv x hx⟩
  have hm : ∀ a b, B a * B b ≤ B (a + b) := fun a b => Submodule.mul_le.2 fun x hx y hy => by
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    show w.v (x * y) ≤ t ^ (a + b)
    rw [w.mul _ hx.1 _ hy.1, pow_add]
    exact mul_le_mul hx.2 hy.2 (w.nonneg _) (pow_nonneg ht _)
  intro j
  induction j with
  | zero => intro x hx; rw [pow_zero] at hx; exact h0 hx
  | succ j ih =>
    intro x hx
    rw [pow_succ] at hx
    exact hm j 1 (mul_le_mul' (fun y hy => ih y hy) h1 hx)

theorem norm_le_of_mem_integralClosure {R : Subalgebra k K} {I : Set K} {f : K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {t : ℝ} (c : w.HasCenter R)
    (hI : I ⊆ w.R) (hf : f ∈ w.R) (hfi : f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I) (ht : 0 ≤ t) (hv : ∀ g ∈ I, w.v g ≤ t) :
    w.v f ≤ t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, cc, hn, hc, he⟩ := hfi
  have hv0 := toFun_zero c
  have hpos : 0 < w.v f := lt_of_le_of_lt ht hlt
  have hb := norm_le_pow_of_mem_span_pow c hI ht hv
  have hsum := norm_sum_lt (w := w) (M := w.v f ^ n) (pow_pos hpos n) hv0 (s := Finset.range n)
    (F := fun i => cc (n - i) * f ^ i) fun i hi => by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨h1, h2⟩ := hb (n - i) _ (hc (n - i))
      refine ⟨mul_mem h1 (pow_mem hf i), ?_⟩
      rw [w.mul _ h1 _ (pow_mem hf i), norm_pow hf i]
      calc w.v (cc (n - i)) * w.v f ^ i ≤ t ^ (n - i) * w.v f ^ i :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg (w.nonneg _) _)
        _ < w.v f ^ (n - i) * w.v f ^ i :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt ht (by omega)) (pow_pos hpos _)
        _ = w.v f ^ n := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  have e2 : f ^ n = - ∑ i ∈ Finset.range n, cc (n - i) * f ^ i := eq_neg_of_add_eq_zero_left he
  have := hsum.2
  rw [← norm_neg hsum.1, ← e2, norm_pow hf] at this
  exact lt_irrefl _ this

end Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties
