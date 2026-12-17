import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.ValuationBounds
open AlgebraicGeometry NNReal

universe u

section

section
variable {B : Type*} [CommRing B] (μ : B → ℝ≥0) (hmul : ∀ x y, μ (x * y) = μ x * μ y)
  (hadd : ∀ x y, μ (x + y) ≤ max (μ x) (μ y)) (hneg : ∀ x, μ (-x) = μ x) (h0 : μ 0 = 0) (hle : ∀ x, μ x ≤ 1)
include hadd h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.sum_le_sup {ι : Type*} (s : Finset ι) (f : ι → B) : μ (∑ i ∈ s, f i) ≤ s.sup fun i => μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (hadd _ _).trans (max_le_max le_rfl ih)

include hmul hle in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.le_pow_of_mem_pow (I : Ideal B) (b : ℝ≥0) (hI : ∀ a ∈ I, μ a ≤ b) :
    ∀ (i : ℕ) (a : B), a ∈ I ^ i → μ a ≤ b ^ i := by
  intro i
  induction i with
  | zero => intro a _; simpa using hle a
  | succ i ih =>
    intro a ha
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [hmul, pow_succ']
      exact mul_le_mul' (hI x hx) (ih y hy)
    · intro x y hx hy
      exact (hadd _ _).trans (max_le hx hy)

include hmul hneg hle in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.le_of_integral_equation (I : Ideal B) (b : ℝ≥0) (hI : ∀ a ∈ I, μ a ≤ b) (y : B) (n : ℕ) (c : ℕ → B)
    (hc : ∀ i, c i ∈ I ^ i) (he : μ (y ^ n + ∑ i ∈ Finset.range n, c (n - i) * y ^ i) = 0) : μ y ≤ b := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < μ y := lt_of_le_of_lt ((zero_le : (0:ℝ≥0) ≤ b)) hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at he
    have : μ y = 0 := by rw [← mul_one y, hmul, he, mul_zero]
    exact absurd this hpos.ne'
  have hsub : μ (y ^ n) ≤ μ (∑ i ∈ Finset.range n, c (n - i) * y ^ i) := by
    have e : y ^ n = (y ^ n + ∑ i ∈ Finset.range n, c (n - i) * y ^ i) +
        -(∑ i ∈ Finset.range n, c (n - i) * y ^ i) := by ring
    rw [e]
    refine (hadd _ _).trans ?_
    rw [he, hneg]
    exact max_le zero_le le_rfl
  have hpow : ∀ m, μ (y ^ m) = μ y ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero]
      refine le_antisymm (hle 1) ?_
      have h1 : μ y = μ y * μ 1 := by rw [← hmul, mul_one]
      by_contra h
      push Not at h
      have : μ y * μ 1 < μ y := mul_lt_of_lt_one_right hpos h
      exact absurd h1 (ne_of_gt this)
    | succ m ih => rw [pow_succ, hmul, ih, pow_succ]
  have hlt2 : (Finset.range n).sup (fun i => μ (c (n - i) * y ^ i)) < μ y ^ n := by
    rw [Finset.sup_lt_iff (by positivity)]
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [hmul, hpow]
    calc μ (c (n - i)) * μ y ^ i ≤ b ^ (n - i) * μ y ^ i :=
          mul_le_mul_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.le_pow_of_mem_pow μ hmul hadd h0 hle I b hI _ _ (hc _)) _
      _ < μ y ^ (n - i) * μ y ^ i := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          exact pow_lt_pow_left₀ hlt ((zero_le : (0:ℝ≥0) ≤ b)) (by omega)
      _ = μ y ^ n := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  have := hsub.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.sum_le_sup μ hadd h0 _ _)
  rw [hpow] at this
  exact absurd (lt_of_le_of_lt this hlt2) (lt_irrefl _)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.valuation_le_sup_of_mem_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (G : Finset O) (e : O) (he : e ∈ Ideal.span (G : Set O)) :
    V.v e ≤ G.sup V.v := by
  induction he using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := V.v) hx
  | zero => simp
  | add x y _ _ hx hy => exact (V.v.map_add x y).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le (V.le_one a)).trans hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.sSup_valuation_map_span {B : Type*} [CommRing B] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (G : Finset B) (τ : B →+* O) :
    sSup ((fun a : O => (V.v a : ℝ)) '' ((Ideal.span (G : Set B)).map τ : Set O)) =
      ((G.sup fun x => V.v (τ x) : ℝ≥0) : ℝ) := by
  classical
  have hspan : (Ideal.span (G : Set B)).map τ = Ideal.span ((G.image τ : Finset O) : Set O) := by
    rw [Ideal.map_span, Finset.coe_image]
  have hsup : (G.image τ).sup V.v = G.sup fun x => V.v (τ x) := by
    rw [Finset.sup_image]; rfl
  rw [hspan]
  apply le_antisymm
  · refine csSup_le ⟨_, 0, Submodule.zero_mem _, rfl⟩ ?_
    rintro _ ⟨e, he, rfl⟩
    rw [← hsup]
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.valuation_le_sup_of_mem_span V _ e he
  · have hbdd : BddAbove ((fun a : O => (V.v a : ℝ)) '' (Ideal.span ((G.image τ : Finset O) : Set O) : Set O)) :=
      ⟨1, by rintro _ ⟨e, -, rfl⟩; exact_mod_cast V.le_one e⟩
    rcases G.eq_empty_or_nonempty with hG | hG
    · subst hG
      simp only [Finset.sup_empty, bot_eq_zero', NNReal.coe_zero]
      exact le_csSup_of_le hbdd ⟨0, Submodule.zero_mem _, rfl⟩ (by simp)
    · obtain ⟨g, hg, hgs⟩ := Finset.exists_mem_eq_sup G hG fun x => V.v (τ x)
      rw [hgs]
      exact le_csSup hbdd ⟨τ g, Ideal.subset_span (by simp only [Finset.coe_image]; exact ⟨g, hg, rfl⟩), rfl⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.ValuationBounds
