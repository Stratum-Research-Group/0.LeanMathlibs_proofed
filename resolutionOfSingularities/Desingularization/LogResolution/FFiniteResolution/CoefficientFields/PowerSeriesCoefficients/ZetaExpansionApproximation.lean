import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ZetaExpansion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {R : Subring Ω} {m : ℕ} {Z : Fin m → R} {ζ : Ω} {b : ℕ}

theorem sum_mem_adicCompletionOrderGe {ι : Type*} (T : Finset ι) {f : ι → Ω} {n : ℕ} (hf : ∀ i ∈ T, f i ∈ adicCompletionOrderGe w R Z n) :
    ∑ i ∈ T, f i ∈ adicCompletionOrderGe w R Z n := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using zero_mem_adicCompletionOrderGe w n
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_adicCompletionOrderGe w (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem exists_zetaExpansion_approx_of_valuationHasSum (hc : ThickLocalUniformization.IsCompleteValuation w) (hR : ∀ x : R, w (x : Ω) ≤ 1) {δ : ℝ≥0} (hδ : δ < 1)
    (hZ : ∀ k, w (Z k : Ω) ≤ δ) (hζ : w ζ = 1) (hb : 0 < b) {Rs : Subring Ω} (hRs : ∀ x : Rs, w (x : Ω) ≤ 1)
    {ms : ℕ} (zs : Fin ms → Rs) (hzs : ∀ k, w (zs k : Ω) ≤ δ)
    (hsplit : ∀ k, ∃ s : R, s ∈ Ideal.span (Set.range Z) ∧ ∃ B, B ≤ b ∧ (zs k : Ω) = (s : Ω) * ζ ^ B)
    (hstep : ∀ f : Rs, ∃ a : Rs, (a : Ω) ∈ R ∧ f - a ∈ Ideal.span (Set.range zs))
    (s0 : R) (hs0 : s0 ∈ Ideal.span (Set.range Z)) {B0 : ℕ} (hB0 : B0 ≤ b) {U0 ψ μ : Ω} (hU : U0 = s0 * ζ ^ B0)
    (psc : ℕ → Ω) (J : ℕ) (g : ℕ → ℕ → Rs) (hg : ∀ j, J < j → psc j = ∑ i ∈ Finset.range (J + 1), g j i * psc i)
    (Ee : ℕ → Rs) (mm : ℕ → R) (B : ℕ → ℕ) (hE1 : ∀ i, w (Ee i : Ω) = 1)
    (hterm : ∀ i, i ≤ J → psc i * U0 ^ i = Ee i * mm i * ζ ^ B i) (hψ : ValuationHasSum w (fun j => psc j * U0 ^ j) ψ)
    (P : ℕ → ℕ → Prop) [∀ t j, Decidable (P t j)] (hμ : 0 < w μ) (hle : ∀ j, j ≤ J → w (psc j * U0 ^ j) ≤ w μ)
    (hP : ∀ j, j ≤ J → w (psc j * U0 ^ j) = w μ → ∀ t, (P t j ↔ B j = t)) :
    ∃ Ψζ : ℕ → Ω, (∀ t, Ψζ t ∈ adicCompletionOrderGe w R Z 0) ∧ (∀ K, ∃ t₀, ∀ t, t₀ ≤ t → Ψζ t ∈ adicCompletionOrderGe w R Z K) ∧
      ValuationHasSum w (fun t => Ψζ t * ζ ^ t) ψ ∧
      ∀ t, w (Ψζ t * ζ ^ t - ∑ j ∈ (Finset.range (J + 1)).filter (fun j => P t j), psc j * U0 ^ j) < w μ := by
  classical
  have hEp := hasZetaExpansion_of_mem_span_pow w hc hR hδ hZ hζ hb hRs zs hzs hsplit hstep
  have hUn : ∀ (x : Rs) n, HasZetaExpansion w R Z ζ b (U0 ^ n * x) n := fun x n => by
    induction n with
    | zero => simpa using hEp 0 x (by simp)
    | succ n ih =>
      have := hasZetaExpansion_mul_zetaPow_succ w hR hb s0 hs0 hB0 ih
      rwa [← hU, ← mul_assoc, ← pow_succ'] at this
  have hUδ : w U0 ≤ δ := by
    have := valuation_le_pow_of_mem_span_pow w hR Z hZ 1 (by rw [pow_one]; exact hs0)
    rw [hU, map_mul, map_pow, hζ, one_pow, mul_one]; simpa using this
  let f : ℕ → ℕ → Ω := fun i k => U0 ^ (J + 1 + k - i) * ((Ee i * g (J + 1 + k) i : Rs) : Ω)
  have hQ : ∀ i, ∃ Q, i ≤ J → ValuationHasSum w (f i) Q := fun i => by
    by_cases hi : i ≤ J
    · obtain ⟨Q, hQ⟩ := WeierstrassPreparation.exists_valuationHasSum_of_tendsto_zero w hc (a := f i) fun ε hε => by
        obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hδ
        refine ⟨N, fun k hk => ?_⟩
        simp only [f, map_mul w, map_pow]
        refine ((mul_le_of_le_one_right zero_le (hRs _)).trans ?_).trans_lt hN
        exact (pow_le_pow_left' hUδ _).trans (pow_le_pow_right_of_le_one' hδ.le (by omega))
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Q hQ using hQ
  choose a haR ha using fun i => hstep (Ee i)
  have hG : ∀ i, ∃ Γ : ℕ → Ω, i ≤ J → (∀ k, Γ k ∈ adicCompletionOrderGe w R Z (max 1 (k / b))) ∧
      ValuationHasSum w (fun k => Γ k * ζ ^ k) (((Ee i - a i : Rs) : Ω) + Q i) := fun i => by
    by_cases hi : i ≤ J
    · obtain ⟨Γ, h⟩ := hasZetaExpansion_add w (hEp 1 (Ee i - a i) (by rw [pow_one]; exact ha i))
        (hasZetaExpansion_of_valuationHasSum w hc hR hδ hZ hζ (d := 1) (fun k => hasZetaExpansion_mono w (by omega) (hUn _ _)) (hQ i hi))
      exact ⟨Γ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Γ hΓ using hG
  let A : ℕ → ℕ → Ω := fun i k => (if k = 0 then (a i : Ω) else 0) + Γ i k
  have hAH : ∀ i, i ≤ J → ∀ k, A i k ∈ adicCompletionOrderGe w R Z (k / b) := fun i hi k => by
    refine add_mem_adicCompletionOrderGe w ?_ (mem_adicCompletionOrderGe_of_le w (le_max_right _ _) ((hΓ i hi).1 k))
    split_ifs with hk
    · subst hk; rw [Nat.zero_div]; exact coe_mem_adicCompletionOrderGe_zero w (Z := Z) ⟨a i, haR i⟩
    · exact zero_mem_adicCompletionOrderGe w _
  have hAs : ∀ i, i ≤ J → ValuationHasSum w (fun k => A i k * ζ ^ k) (Ee i + Q i) := fun i hi => by
    have h1 := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero (w := w) (a := fun k => (if k = 0 then (a i : Ω) else 0) * ζ ^ k) 1
      (fun k hk => by rw [if_neg (by omega), zero_mul])
    have h2 := WeierstrassPreparation.valuationHasSum_add w h1 (hΓ i hi).2
    have e : ∑ k ∈ Finset.range 1, (if k = 0 then (a i : Ω) else 0) * ζ ^ k + (((Ee i - a i : Rs) : Ω) + Q i) =
        Ee i + Q i := by
      rw [Finset.sum_range_one, if_pos rfl, pow_zero]; push_cast; ring
    rw [e] at h2
    exact AdicExpansion.valuationHasSum_congr w (fun k => by simp only [A]; ring) h2
  have hJ : ∀ {i}, i ∈ Finset.range (J + 1) → i ≤ J := fun hi => Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hψe : ψ = ∑ i ∈ Finset.range (J + 1), (mm i : Ω) * ζ ^ B i * (Ee i + Q i) := by
    have h1 := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero (w := w) (a := fun j => if j < J + 1 then psc j * U0 ^ j else 0) (J + 1)
      (fun k hk => if_neg (by omega))
    have h2 := WeierstrassPreparation.valuationHasSum_shift w (WeierstrassPreparation.valuationHasSum_finsetSum w (Finset.range (J + 1)) _ _ fun i hi =>
      AdicExpansion.valuationHasSum_mul_left w ((mm i : Ω) * ζ ^ B i) (hQ i (hJ hi))) (J + 1)
    have h3 := WeierstrassPreparation.valuationHasSum_add w h1 h2
    refine (WeierstrassPreparation.valuationHasSum_unique w hψ (AdicExpansion.valuationHasSum_congr w (fun j => ?_) h3)).trans ?_
    · by_cases hj : j < J + 1
      · rw [if_pos hj, if_neg (by omega), add_zero]
      · rw [if_neg hj, if_pos (by omega), zero_add, hg j (by omega), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := hJ hi
        have e1 : J + 1 + (j - (J + 1)) = j := by omega
        have e2 : U0 ^ j = U0 ^ i * U0 ^ (j - i) := by rw [← pow_add]; congr 1; omega
        simp only [f, e1]
        rw [e2]; push_cast
        linear_combination (-(g j i : Ω) * U0 ^ (j - i)) * hterm i hi'
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_pos (Finset.mem_range.1 hi), hterm i (hJ hi)]; ring
  let T : ℕ → ℕ → Ω := fun i t => (mm i : Ω) * if B i ≤ t then A i (t - B i) else 0
  have hTH : ∀ n t, (∀ i, i ≤ J → B i ≤ t → n ≤ (t - B i) / b) → ∑ i ∈ Finset.range (J + 1), T i t ∈ adicCompletionOrderGe w R Z n :=
    fun n t h => sum_mem_adicCompletionOrderGe w _ fun i hi => mul_mem_adicCompletionOrderGe w hR _ (by
      split_ifs with hB
      · exact mem_adicCompletionOrderGe_of_le w (h i (hJ hi) hB) (hAH i (hJ hi) _)
      · exact zero_mem_adicCompletionOrderGe w _)
  refine ⟨fun t => ∑ i ∈ Finset.range (J + 1), T i t, fun t => hTH 0 t fun _ _ _ => Nat.zero_le _, fun K =>
    ⟨(Finset.range (J + 1)).sup B + K * b, fun t ht => hTH K t fun i hi _ => ?_⟩, ?_, fun t => ?_⟩
  · have : B i ≤ (Finset.range (J + 1)).sup B := Finset.le_sup (f := B) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact (Nat.le_div_iff_mul_le hb).2 (by omega)
  · rw [hψe]
    refine AdicExpansion.valuationHasSum_congr w (fun t => ?_) (WeierstrassPreparation.valuationHasSum_finsetSum w (Finset.range (J + 1)) _ _ fun i hi =>
      AdicExpansion.valuationHasSum_mul_left w ((mm i : Ω) * ζ ^ B i) (WeierstrassPreparation.valuationHasSum_shift w (hAs i (hJ hi)) (B i)))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T]
    split_ifs with hB
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hB
      rw [Nat.add_sub_cancel_left, pow_add]; ring
    · ring
  · rw [Finset.sum_filter, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine w.map_sum_lt hμ.ne' fun i hi => ?_
    have hi' := hJ hi
    have hm : w (psc i * U0 ^ i) = w (mm i : Ω) := by
      rw [hterm i hi', map_mul, map_mul, map_pow, hE1, hζ, one_pow, one_mul, mul_one]
    have hΓ1 : ∀ k, w (Γ i k) < 1 := fun k =>
      (valuation_le_pow_of_mem_adicCompletionOrderGe w hR hZ (mem_adicCompletionOrderGe_of_le w (le_max_left _ _) ((hΓ i hi').1 k))).trans_lt (by rw [pow_one]; exact hδ)
    have key : ∀ x : Ω, w x < 1 → w ((mm i : Ω) * x * ζ ^ t) < w μ := fun x hx => by
      rw [map_mul, map_mul, map_pow, hζ, one_pow, mul_one, ← hm]
      exact (mul_le_mul_of_nonneg_right (hle i hi') zero_le).trans_lt (mul_lt_of_lt_one_right hμ hx)
    rcases (hle i hi').lt_or_eq with hlt | heq
    · refine w.map_sub_lt ?_ (by split_ifs; exacts [hlt, by simpa using hμ])
      have : w (if B i ≤ t then A i (t - B i) else 0) ≤ 1 := by
        split_ifs
        · simpa using valuation_le_pow_of_mem_adicCompletionOrderGe w hR hZ (mem_adicCompletionOrderGe_of_le w (Nat.zero_le _) (hAH i hi' _))
        · simp
      simp only [T]
      rw [map_mul, map_mul, map_pow, hζ, one_pow, mul_one, ← hm]
      exact (mul_le_of_le_one_right zero_le this).trans_lt hlt
    · by_cases hBt : B i = t
      · rw [if_pos ((hP i hi' heq t).2 hBt), hterm i hi']
        have e : T i t * ζ ^ t - Ee i * mm i * ζ ^ B i = (mm i : Ω) * (Γ i 0 - ((Ee i - a i : Rs) : Ω)) * ζ ^ t := by
          simp only [T, A, hBt, le_refl, if_true, Nat.sub_self]; push_cast; ring
        rw [e]
        refine key _ (w.map_sub_lt (hΓ1 0) ?_)
        exact (valuation_le_pow_of_mem_span_pow w hRs zs hzs 1 (by rw [pow_one]; exact ha i)).trans_lt (by rw [pow_one]; exact hδ)
      · rw [if_neg (fun h => hBt ((hP i hi' heq t).1 h)), sub_zero]
        refine key _ ?_
        split_ifs with hB
        · simp only [A]; rw [if_neg (by omega), zero_add]; exact hΓ1 _
        · simp

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion
