import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RestrictedDivision
open MvPowerSeries

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner

variable {E : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {r s : ℕ}

lemma coeff_sum_smul (B : Finset (Fin s × (Fin r →₀ ℕ)))
    (c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E)
    (g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E) (i : Fin s) (μ : Fin r →₀ ℕ) :
    MvPowerSeries.coeff μ ((∑ β ∈ B, c β • g β) i) =
      ∑ β ∈ B, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal μ, MvPowerSeries.coeff q.1 (c β) * MvPowerSeries.coeff q.2 (g β i) := by
  classical
  simp [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, coeff_mul]

section
variable {M : Set (Fin s → MvPowerSeries (Fin r) E)} (hM : RestrictionClosedSubmodule M)
  {B : Finset (Fin s × (Fin r →₀ ℕ))} {g : Fin s × (Fin r →₀ ℕ) → Fin s → MvPowerSeries (Fin r) E}
  {ε : ℝ} (hε : 1 / 2 ≤ ε) (hε1 : ε < 1) (hgM : ∀ β ∈ B, g β ∈ M) (hg1 : ∀ β ∈ B, coeff (g β) β = 1)
  (hgle : ∀ β ∈ B, ∀ ρ, ‖coeff (g β) ρ‖ ≤ 1) (hgε : ∀ β ∈ B, ∀ ρ, index β < index ρ → ‖coeff (g β) ρ‖ ≤ ε)
  (hdiv : ∀ x ∈ M, ∀ π, IsLeadingTerm x π → ∃ β ∈ B, ∃ ν, π = (β.1, β.2 + ν))
include hM hε hε1 hgM hg1 hgle hgε hdiv

lemma eq_tsum_monomial (N : ℝ) (hN : 0 < N) (x : Fin s → MvPowerSeries (Fin r) E) (hx : x ∈ M)
    (hxN : ∀ ρ, ‖coeff x ρ‖ ≤ N) :
    ∃ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E, (∀ β, IsRestricted (c β)) ∧
      (∀ β μ, ‖MvPowerSeries.coeff μ (c β)‖ ≤ N) ∧ x = ∑ β ∈ B, c β • g β := by
  classical
  have hε0 : 0 ≤ ε := by linarith
  have step : ∀ (n : ℕ) (y : Fin s → MvPowerSeries (Fin r) E),
      ∃ c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E,
      (y ∈ M ∧ ∀ ρ, ‖coeff y ρ‖ ≤ N * ε ^ n) → ((∀ β μ, ‖MvPowerSeries.coeff μ (c β)‖ ≤ N * ε ^ n) ∧
        (∀ β, {μ | MvPowerSeries.coeff μ (c β) ≠ 0}.Finite) ∧ y - ∑ β ∈ B, c β • g β ∈ M ∧
        ∀ ρ, ‖coeff (y - ∑ β ∈ B, c β • g β) ρ‖ ≤ N * ε ^ (n + 1)) := by
    intro n y
    by_cases h : y ∈ M ∧ ∀ ρ, ‖coeff y ρ‖ ≤ N * ε ^ n
    · have hpos : 0 < N * ε ^ n := mul_pos hN (pow_pos (by linarith) n)
      obtain ⟨c, h1, h2, h3, h4⟩ :=
        exists_quotient_remainder hM hε hgM hg1 hgle hgε hdiv (N * ε ^ n) hpos y h.1 h.2
      refine ⟨c, fun _ => ⟨h1, h2, h3, fun ρ => (h4 ρ).trans (le_of_eq (by ring))⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose C hC using step
  obtain ⟨seq, hseq0, hseqS⟩ : ∃ seq : ℕ → Fin s → MvPowerSeries (Fin r) E, seq 0 = x ∧
      ∀ n, seq (n + 1) = seq n - ∑ β ∈ B, C n (seq n) β • g β :=
    ⟨fun n => Nat.rec x (fun n y => y - ∑ β ∈ B, C n y β • g β) n, rfl, fun n => rfl⟩
  have hinv : ∀ n, seq n ∈ M ∧ ∀ ρ, ‖coeff (seq n) ρ‖ ≤ N * ε ^ n := by
    intro n
    induction n with
    | zero => rw [hseq0]; exact ⟨hx, fun ρ => by simpa using hxN ρ⟩
    | succ n ih => rw [hseqS]; exact ⟨(hC n _ ih).2.2.1, (hC n _ ih).2.2.2⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ → Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E,
      ∀ n, d n = C n (seq n) := ⟨_, fun n => rfl⟩
  have hd : ∀ n, _ := fun n => hd_def n ▸ hC n (seq n) (hinv n)
  have hgeo : Summable (fun n : ℕ => N * ε ^ n) :=
    (summable_geometric_of_lt_one hε0 hε1).mul_left N
  have hsumm : ∀ β μ, Summable (fun n => MvPowerSeries.coeff μ (d n β)) := fun β μ =>
    Summable.of_norm_bounded hgeo fun n => (hd n).1 β μ
  let c : Fin s × (Fin r →₀ ℕ) → MvPowerSeries (Fin r) E := fun β μ => ∑' n, MvPowerSeries.coeff μ (d n β)
  have hc : ∀ β μ, MvPowerSeries.coeff μ (c β) = ∑' n, MvPowerSeries.coeff μ (d n β) := fun β μ => rfl
  have hpow : ∀ n, N * ε ^ n ≤ N := fun n =>
    mul_le_of_le_one_right hN.le (pow_le_one₀ hε0 hε1.le)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro β δ hδ
    obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (div_pos hδ hN) hε1
    have hn0' : N * ε ^ n0 < δ := by rwa [lt_div_iff₀ hN, mul_comm] at hn0
    refine (Set.Finite.biUnion (Set.finite_Iio n0) fun n _ => (hd n).2.1 β).subset ?_
    intro μ hμ
    simp only [Set.mem_ofPred_eq] at hμ
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_ofPred_eq, not_exists, not_not] at hno
    have : ‖MvPowerSeries.coeff μ (c β)‖ ≤ N * ε ^ n0 := by
      rw [hc]
      refine norm_tsum_le_of_ultrametric (by positivity) fun n => ?_
      by_cases hn : n < n0
      · show ‖MvPowerSeries.coeff μ (d n β)‖ ≤ _
        rw [hno n hn, norm_zero]; positivity
      · exact ((hd n).1 β μ).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hε1.le (not_lt.1 hn)) hN.le)
    linarith
  · intro β μ
    rw [hc]
    exact norm_tsum_le_of_ultrametric hN.le fun n => ((hd n).1 β μ).trans (hpow n)
  · funext i
    ext μ
    rw [coeff_sum_smul]
    set A := Finset.HasAntidiagonal.antidiagonal μ with hA
    have hF : ∀ β (q : (Fin r →₀ ℕ) × (Fin r →₀ ℕ)),
        Summable (fun n => MvPowerSeries.coeff q.1 (d n β) * MvPowerSeries.coeff q.2 (g β i)) :=
      fun β q => (hsumm β q.1).mul_right _
    obtain ⟨t, ht⟩ : ∃ t : ℕ → E, ∀ n, t n = ∑ β ∈ B, ∑ q ∈ A,
        MvPowerSeries.coeff q.1 (d n β) * MvPowerSeries.coeff q.2 (g β i) := ⟨_, fun n => rfl⟩
    have ht' : ∀ n, t n = coeff (∑ β ∈ B, d n β • g β) (i, μ) := fun n => by
      rw [ht]; exact (coeff_sum_smul _ _ _ _ _).symm
    have htS : Summable t := by
      have : t = fun n => ∑ β ∈ B, ∑ q ∈ A, MvPowerSeries.coeff q.1 (d n β) * MvPowerSeries.coeff q.2 (g β i) := funext ht
      rw [this]
      exact summable_sum fun β _ => summable_sum fun q _ => hF β q
    have hpart : ∀ K, ∑ n ∈ Finset.range K, t n = MvPowerSeries.coeff μ (x i) - coeff (seq K) (i, μ) := by
      intro K
      induction K with
      | zero => simp [coeff, hseq0]
      | succ K ih =>
        rw [Finset.sum_range_succ, ih, hseqS, coeff_sub, ht', hd_def]
        ring
    have hlim : Filter.Tendsto (fun K => ∑ n ∈ Finset.range K, t n) Filter.atTop
        (nhds (MvPowerSeries.coeff μ (x i))) := by
      simp only [hpart]
      have h0 : Filter.Tendsto (fun K => coeff (seq K) (i, μ)) Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (fun K => (hinv K).2 (i, μ)) ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε1).const_mul N
      simpa using (tendsto_const_nhds (x := MvPowerSeries.coeff μ (x i))).sub h0
    have hS := (htS.hasSum_iff_tendsto_nat.2 hlim).tsum_eq
    have e1 : (∑' n, ∑ β ∈ B, ∑ q ∈ A, MvPowerSeries.coeff q.1 (d n β) * MvPowerSeries.coeff q.2 (g β i)) =
        ∑ β ∈ B, ∑' n, ∑ q ∈ A, MvPowerSeries.coeff q.1 (d n β) * MvPowerSeries.coeff q.2 (g β i) :=
      Summable.tsum_finsetSum fun β _ => summable_sum fun q _ => hF β q
    have e2 : ∀ β, (∑' n, ∑ q ∈ A, MvPowerSeries.coeff q.1 (d n β) * MvPowerSeries.coeff q.2 (g β i)) =
        ∑ q ∈ A, ∑' n, MvPowerSeries.coeff q.1 (d n β) * MvPowerSeries.coeff q.2 (g β i) :=
      fun β => Summable.tsum_finsetSum fun q _ => hF β q
    have htt : (fun n => t n) = fun n => ∑ β ∈ B, ∑ q ∈ A, MvPowerSeries.coeff q.1 (d n β) * MvPowerSeries.coeff q.2 (g β i) :=
      funext ht
    rw [← hS, htt, e1]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [e2]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [tsum_mul_right, hc]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TateAlgebraGroebner
