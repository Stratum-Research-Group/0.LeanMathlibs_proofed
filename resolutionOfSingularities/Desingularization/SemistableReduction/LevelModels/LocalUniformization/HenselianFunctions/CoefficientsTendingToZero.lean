import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowTranslateFiniteObstruction
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace FlowRingFormIffBallForm
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def TendsToZero (s : ℕ → Ω) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N, ∀ e, N ≤ e → ‖s e‖ ≤ ε

theorem tendsToZero_of_norm_le_geometric (s : ℕ → Ω) (K r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (hs : ∀ e, ‖s e‖ ≤ K * r ^ e) :
    TendsToZero s := by
  intro ε hε
  have ht : Filter.Tendsto (fun e : ℕ => K * r ^ e) Filter.atTop (nhds (K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul K
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  exact ⟨N, fun e he => (hs e).trans (hN e he)⟩

theorem exists_bound_lt_one_of_tendsToZero (s : ℕ → Ω) (hs : TendsToZero s) (hs1 : ∀ e, 0 < e → ‖s e‖ < 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ e, 0 < e → ‖s e‖ ≤ θ := by
  obtain ⟨N, hN⟩ := hs (1 / 2) (by norm_num)
  let M : ℝ≥0 := (Finset.range N).sup (fun e => ‖s (e + 1)‖₊)
  have hM : M < 1 := by
    refine (Finset.sup_lt_iff (by simp)).2 (fun e _ => ?_)
    rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    exact hs1 _ (Nat.succ_pos e)
  have hM' : (M : ℝ) < 1 := by exact_mod_cast hM
  refine ⟨max (1 / 2) M, le_max_of_le_left (by norm_num), max_lt (by norm_num) hM', fun e he => ?_⟩
  by_cases h : N ≤ e
  · exact le_max_of_le_left (hN e h)
  · apply le_max_of_le_right
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    have h1 : ‖s (j + 1)‖₊ ≤ M :=
      Finset.le_sup (f := fun e => ‖s (e + 1)‖₊) (Finset.mem_range.2 (by omega))
    have h2 := NNReal.coe_le_coe.2 h1
    rwa [coe_nnnorm] at h2

theorem inverse_tendsToZero_of_convolution_eq {s t : ℕ → Ω} (hs0 : s 0 = 1) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hsθ : ∀ e, 0 < e → ‖s e‖ ≤ θ) (hs : TendsToZero s)
    (hst : ∀ e, convolution s t e = if e = 0 then 1 else 0) : (∀ e, ‖t e‖ ≤ 1) ∧ TendsToZero t := by
  have hs1 : ∀ e, ‖s e‖ ≤ 1 := fun e => by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, hs0, norm_one]
    · exact (hsθ e h).trans hθ.le
  have ht1 : ∀ e, ‖t e‖ ≤ 1 := fun e =>
    (norm_inverse_le_one_and_lt_one hs0 hs1 (fun e he => lt_of_le_of_lt (hsθ e he) hθ) hst e).1
  refine ⟨ht1, fun ε hε => ?_⟩
  obtain ⟨A₀, hA₀⟩ := hs ε hε
  set A := A₀ + 1
  have hA : ∀ a, A ≤ a → ‖s a‖ ≤ ε := fun a ha => hA₀ a (by omega)
  have hrec : ∀ e, 0 < e → t e = -∑ i ∈ Finset.range e, s (i + 1) * t (e - (i + 1)) := by
    intro e he
    have h := hst e
    rw [convolution_eq_sum_range, Finset.sum_range_succ', hs0, one_mul, Nat.sub_zero, if_neg (by omega)] at h
    linear_combination h
  have claim : ∀ j : ℕ, ∀ e, j * A ≤ e → ‖t e‖ ≤ max ε (θ ^ j) := by
    intro j
    induction j with
    | zero => intro e _; rw [pow_zero]; exact le_max_of_le_right (ht1 e)
    | succ j ih =>
      intro e he
      have hA1 : 1 ≤ A := Nat.succ_pos A₀
      have hAA : A ≤ (j + 1) * A := Nat.le_mul_of_pos_left A (Nat.succ_pos j)
      have hepos : 0 < e := by omega
      rw [hrec e hepos, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (le_max_of_le_left hε.le) (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [norm_mul]
      by_cases hi' : A ≤ i + 1
      · calc ‖s (i + 1)‖ * ‖t (e - (i + 1))‖ ≤ ε * 1 := by
              gcongr
              · exact hA _ hi'
              · exact ht1 _
          _ ≤ max ε (θ ^ (j + 1)) := by rw [mul_one]; exact le_max_left _ _
      · have h2 : j * A ≤ e - (i + 1) := by
          have : (j + 1) * A = j * A + A := by ring
          omega
        calc ‖s (i + 1)‖ * ‖t (e - (i + 1))‖ ≤ θ * max ε (θ ^ j) := by
              gcongr
              · exact hsθ _ (Nat.succ_pos i)
              · exact ih _ h2
          _ ≤ max ε (θ ^ (j + 1)) := by
              rw [mul_max_of_nonneg _ _ hθ0, pow_succ']
              exact max_le_max (by nlinarith) le_rfl
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hθ
  exact ⟨j * A, fun e he => (claim j e he).trans (max_le le_rfl hj.le)⟩

theorem tendsToZero_convolution {s t : ℕ → Ω} (Ks Kt : ℝ) (hKs : 0 ≤ Ks) (hKt : 0 ≤ Kt) (hsK : ∀ e, ‖s e‖ ≤ Ks)
    (htK : ∀ e, ‖t e‖ ≤ Kt) (hs : TendsToZero s) (ht : TendsToZero t) : TendsToZero (convolution s t) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hs (ε / (Kt + 1)) (by positivity)
  obtain ⟨B, hB⟩ := ht (ε / (Ks + 1)) (by positivity)
  refine ⟨A + B, fun e he => ?_⟩
  unfold convolution
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [norm_mul]
  by_cases h : A ≤ p.1
  · calc ‖s p.1‖ * ‖t p.2‖ ≤ ε / (Kt + 1) * Kt := by
          gcongr
          · exact hA _ h
          · exact htK _
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  · have h2 : B ≤ p.2 := by omega
    calc ‖s p.1‖ * ‖t p.2‖ ≤ Ks * (ε / (Ks + 1)) := by
          gcongr
          · exact hsK _
          · exact hB _ h2
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
