import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierSplitting
open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem exists_lt_forall_lt_le (a : ℕ → ℝ) (ε : ℝ) (S : ℕ → Prop) (h : ∀ n, S n → a n < ε) :
    ∀ N, ∃ δ < ε, ∀ n < N, S n → a n ≤ δ
  | 0 => ⟨ε - 1, by linarith, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | N + 1 => by
    classical
    obtain ⟨δ, hδ, hδN⟩ := exists_lt_forall_lt_le a ε S h N
    refine ⟨max δ (if S N then a N else ε - 1), max_lt hδ (by split_ifs with h0; exacts [h N h0, by linarith]),
      fun n hn hn0 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · exact (hδN n hn hn0).trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [if_pos hn0])

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem norm_tsum_eq_of_dominant {t : ℕ → P} {B ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hB : ∀ l, ‖t l‖ ≤ B * ρ ^ l) {i₀ : ℕ} (hdom : ∀ l, l ≠ i₀ → ‖t l‖ < ‖t i₀‖) :
    ‖∑' l, t l‖ = ‖t i₀‖ := by
  classical
  have hsum : Summable t := summable_of_norm_le_geometric hρ0 hρ hB
  set ε := ‖t i₀‖
  have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg _) (hdom (i₀ + 1) (by omega))
  have htend : Tendsto (fun l => B * ρ ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul B
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδN⟩ := exists_lt_forall_lt_le (fun l => ‖t l‖) ε (fun l => l ≠ i₀) (fun l hl => hdom l hl) N
  set δ' := max δ (ε / 2)
  have hδ' : δ' < ε := max_lt hδ (half_lt_self hε)
  have hall : ∀ l, l ≠ i₀ → ‖t l‖ ≤ δ' := by
    intro l hl
    by_cases h : l < N
    · exact (hδN l h hl).trans (le_max_left _ _)
    · have := hN l (not_lt.1 h)
      rw [Real.dist_eq, sub_zero] at this
      exact (hB l).trans ((le_abs_self _).trans this.le) |>.trans (le_max_right _ _)
  have hsum' : Summable fun l => if l = i₀ then 0 else t l := by
    apply summable_of_norm_le_geometric hρ0 hρ (B := B)
    intro l; split_ifs
    · rw [norm_zero]; exact (norm_nonneg _).trans (hB l)
    · exact hB l
  have hsplit : ∑' l, t l = t i₀ + ∑' l, (if l = i₀ then 0 else t l) := by
    have h1 := (hasSum_ite_eq i₀ (t i₀)).add hsum'.hasSum
    refine (HasSum.tsum_eq ?_)
    convert h1 using 1
    funext l; split_ifs with h <;> simp [h]
  rw [hsplit]
  have hrest : ‖∑' l, (if l = i₀ then 0 else t l)‖ ≤ δ' :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le ((norm_nonneg _).trans (hall (i₀ + 1) (by omega))) fun l => by
      split_ifs with h
      · rw [norm_zero]; exact (norm_nonneg _).trans (hall (i₀ + 1) (by omega))
      · exact hall l h
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hrest.trans_lt hδ').ne',
    max_eq_left (hrest.trans hδ'.le)]

end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ)
  [hp : Fact p.Prime] [CharP P p]

theorem setOf_artinSchreierSplitsOn_eq_Ioo [IsAlgClosed P] {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : BoundedCoeffs g) {A : ℝ}
    (hA : ∀ n, ‖coeff n G‖ ≤ A) (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1)
    (hGp : ∀ n, p ∣ n → coeff n G = 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {m : ℕ}
    (hdom : ∀ n, n ≠ m → ‖coeff n G‖ * s ^ n < ‖coeff m G‖ * s ^ m)
    (hM : 1 < ‖coeff m G‖ * s ^ m) {c : P} (hc : ‖c‖ = s) :
    {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p π H c r} = Set.Ioo 0 (s / (‖coeff m G‖ * s ^ m)) := by
  set M := ‖coeff m G‖ * s ^ m with hMdef
  have bG : BoundedCoeffs G := ⟨A, hA⟩
  have hc1 : ‖c‖ < 1 := hc ▸ hs1
  have hM0 : 0 < M := lt_trans one_pos hM
  have hle : ∀ n, ‖coeff n G‖ * s ^ n ≤ M := fun n => by
    by_cases h : n = m
    · rw [h]
    · exact (hdom n h).le
  have hGm : coeff m G ≠ 0 := by
    intro h; rw [hMdef, h, norm_zero, zero_mul] at hM; linarith
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hGm (hGp 0 (dvd_zero p)))
  have hpm : ¬ p ∣ m := fun h => hGm (hGp m h)
  have hb : ∀ n, ‖coeff n (taylorExpansionAt c G)‖ ≤ M / s ^ n := by
    intro n
    refine norm_coeff_taylorExpansionAt_le hc.le (by positivity) fun l => ?_
    rw [le_div_iff₀ (pow_pos hs0 n), mul_assoc, ← pow_add]
    exact hle (l + n)
  have h1 : ‖coeff 1 (taylorExpansionAt c G)‖ = M / s := by
    rw [taylorExpansionAt, coeff_mk]
    have hterm : ∀ l, ‖(((l + 1).choose 1 : ℕ) : P) * coeff (l + 1) G * c ^ l‖ =
        ‖((l + 1 : ℕ) : P)‖ * ‖coeff (l + 1) G‖ * s ^ l := by
      intro l; rw [Nat.choose_one_right, norm_mul, norm_mul, norm_pow, hc]
    have hmm : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [norm_tsum_eq_of_dominant (norm_nonneg c) hc1 (B := A) (i₀ := m - 1)
      (fun l => (norm_choose_mul_coeff_mul_pow_le c G 1 l).trans (mul_le_mul_of_nonneg_right (hA _) (by positivity)))]
    · rw [hterm, hmm, hnat m hpm, one_mul, hMdef, eq_div_iff hs0.ne', mul_assoc, ← pow_succ, hmm]
    · intro l hl
      rw [hterm, hterm, hmm, hnat m hpm, one_mul]
      have hl1 : l + 1 ≠ m := fun h => hl (by omega)
      have e1 : M = ‖coeff m G‖ * s ^ (m - 1) * s := by rw [hMdef, mul_assoc, ← pow_succ, hmm]
      have h3 : ‖coeff (l + 1) G‖ * s ^ l * s < ‖coeff m G‖ * s ^ (m - 1) * s := by
        rw [← e1, mul_assoc, ← pow_succ]; exact hdom (l + 1) hl1
      have h2 := lt_of_mul_lt_mul_right h3 hs0.le
      calc ‖((l + 1 : ℕ) : P)‖ * ‖coeff (l + 1) G‖ * s ^ l ≤ 1 * ‖coeff (l + 1) G‖ * s ^ l := by
            gcongr; exact IsUltrametricDist.norm_natCast_le_one P _
        _ < ‖coeff m G‖ * s ^ (m - 1) := by rw [one_mul]; exact h2
  have hsM : s / M < s := div_lt_self hs0 hM
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨hr0, hr1, hsp⟩
    refine ⟨hr0, ?_⟩
    by_contra hcon
    push Not at hcon
    exact not_artinSchreierSplitsOn_of_coeff_one_dominant p hπ hH bg bG hc1 hr0.le hr1 hs0 hM h1
      (fun i _ => hb (p ^ i)) hcon hsp
  · rintro ⟨hr0, hrlt⟩
    have hr1 : r < 1 := hrlt.trans (hsM.trans hs1)
    refine ⟨hr0, hr1, ?_⟩
    have hq : M * (r / s) < 1 := by
      rw [lt_div_iff₀ hM0] at hrlt
      rw [mul_div_assoc', div_lt_one hs0]; linarith
    have hrs : r / s < 1 := by
      have : r < s := hrlt.trans hsM
      rwa [div_lt_one hs0]
    have hbd : ∀ n, ‖coeff n (taylorExpansionAt c G)‖ * r ^ n ≤ M * (r / s) ^ n := fun n => by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hs0 n), mul_assoc, mul_comm (r ^ n),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hs0 n)).1 (hb n)) (by positivity)
    refine artinSchreierSplitsOn_of_norm_coeff_mul_pow_lt_one p hπ hH bg bG hc1 hr0.le hr1 ?_ ?_
    · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrs).const_mul M
      rw [mul_zero] at ht
      exact squeeze_zero (fun n => by positivity) hbd ht
    · intro n hn
      refine (hbd n).trans_lt (lt_of_le_of_lt ?_ hq)
      exact mul_le_mul_of_nonneg_left (by
        calc (r / s) ^ n ≤ (r / s) ^ 1 := pow_le_pow_of_le_one (by positivity) hrs.le hn
          _ = r / s := pow_one _) hM0.le

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc
