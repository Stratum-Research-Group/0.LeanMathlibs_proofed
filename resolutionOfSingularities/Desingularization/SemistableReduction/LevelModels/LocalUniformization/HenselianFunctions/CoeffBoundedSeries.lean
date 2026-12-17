import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.InvariantRadius
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem coeff_add (A : FormalFlow L) (e : ℕ) (f g : L) : A.coeff e (f + g) = A.coeff e f + A.coeff e g := by
  simp [FormalFlow.coeff, seriesCoeff, map_add]

theorem coeff_mul (A : FormalFlow L) (e : ℕ) (f g : L) :
    A.coeff e (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, A.coeff p.1 f * A.coeff p.2 g := by
  simp only [FormalFlow.coeff, seriesCoeff, map_mul, PowerSeries.coeff_mul]
  push_cast
  rfl

theorem coeff_algebraMap (A : FormalFlow L) (e : ℕ) (c : k) :
    A.coeff e (algebraMap k L c) = if e = 0 then algebraMap k Ω c else 0 := by
  simp only [FormalFlow.coeff, seriesCoeff, AlgHom.commutes]
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem coeff_zero_eq_self (A : FormalFlow L) (f : L) : A.coeff 0 f = f := by
  simp [FormalFlow.coeff, seriesCoeff, A.τ0]

theorem nnnorm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (x : ι → Ω) (C : ℝ≥0) (h : ∀ i ∈ s, ‖x i‖₊ ≤ C) :
    ‖∑ i ∈ s, x i‖₊ ≤ C :=
  IsUltrametricDist.nnnorm_sum_le_of_forall_le h

theorem nnnorm_le_of_hasSum_of_le {x : ℕ → Ω} {s : Ω} (hs : HasSum x s) (C : ℝ≥0) (h : ∀ i, ‖x i‖₊ ≤ C) :
    ‖s‖₊ ≤ C := by
  have ht := ((continuous_nnnorm.tendsto s).comp hs.tendsto_sum_nat)
  exact le_of_tendsto' ht fun n => nnnorm_sum_le_of_forall_le _ _ C fun i _ => h i

def CoeffBounded (A : FormalFlow L) (t M : ℝ≥0) (f : L) : Prop := ∀ e, ‖A.coeff e f‖₊ * t ^ e ≤ M

theorem coeffBounded_mul (A : FormalFlow L) {t M₁ M₂ : ℝ≥0} {f g : L} (hf : CoeffBounded A t M₁ f) (hg : CoeffBounded A t M₂ g) :
    CoeffBounded A t (M₁ * M₂) (f * g) := by
  intro e
  rw [coeff_mul]
  have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e,
      ‖A.coeff p.1 f * A.coeff p.2 g‖₊ * t ^ e ≤ M₁ * M₂ := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [nnnorm_mul, ← hp, pow_add]
    calc ‖A.coeff p.1 f‖₊ * ‖A.coeff p.2 g‖₊ * (t ^ p.1 * t ^ p.2)
        = (‖A.coeff p.1 f‖₊ * t ^ p.1) * (‖A.coeff p.2 g‖₊ * t ^ p.2) := by ring
      _ ≤ M₁ * M₂ := mul_le_mul' (hf _) (hg _)
  by_cases ht : t ^ e = 0
  · rw [ht, mul_zero]; exact zero_le
  · have ht' : 0 < t ^ e := pos_iff_ne_zero.mpr ht
    rw [← le_div_iff₀ ht']
    exact nnnorm_sum_le_of_forall_le _ _ _ fun p hp => (le_div_iff₀ ht').mpr (key p hp)

theorem coeffBounded_add (A : FormalFlow L) {t M : ℝ≥0} {f g : L} (hf : CoeffBounded A t M f) (hg : CoeffBounded A t M g) :
    CoeffBounded A t M (f + g) := by
  intro e
  rw [coeff_add]
  calc ‖A.coeff e f + A.coeff e g‖₊ * t ^ e ≤ max ‖A.coeff e f‖₊ ‖A.coeff e g‖₊ * t ^ e := by
        gcongr; exact IsUltrametricDist.norm_add_le_max _ _
    _ = max (‖A.coeff e f‖₊ * t ^ e) (‖A.coeff e g‖₊ * t ^ e) := max_mul_of_nonneg _ _ zero_le
    _ ≤ M := max_le (hf e) (hg e)

theorem coeffBounded_algebraMap (A : FormalFlow L) (t : ℝ≥0) (c : k) (hc : ‖algebraMap k Ω c‖₊ ≤ 1) :
    CoeffBounded A t 1 (algebraMap k L c) := by
  intro e
  rw [coeff_algebraMap]
  split_ifs with he
  · simp [he, hc]
  · simp

theorem coeffBounded_mono (A : FormalFlow L) {t t' M : ℝ≥0} {f : L} (hf : CoeffBounded A t M f) (h : t' ≤ t) : CoeffBounded A t' M f :=
  fun e => le_trans (by gcongr) (hf e)

theorem nnnorm_sum_mul_le_of_forall_le {ι : Type*} (s : Finset ι) (x : ι → Ω) (a C : ℝ≥0)
    (h : ∀ i ∈ s, ‖x i‖₊ * a ≤ C) : ‖∑ i ∈ s, x i‖₊ * a ≤ C := by
  by_cases ha : a = 0
  · rw [ha, mul_zero]; exact zero_le
  · have ha' : 0 < a := pos_iff_ne_zero.mpr ha
    rw [← le_div_iff₀ ha']
    exact nnnorm_sum_le_of_forall_le _ _ _ fun i hi => (le_div_iff₀ ha').mpr (h i hi)

theorem coeffBounded_quotient_of_coeff_le (A : FormalFlow L) {t M : ℝ≥0} {q d n : L} (hqd : q * d = n) (hd0 : (d : Ω) ≠ 0)
    (hd : ∀ e, 1 ≤ e → ‖A.coeff e d‖₊ * t ^ e ≤ ‖(d : Ω)‖₊)
    (hn : ∀ e, ‖A.coeff e n‖₊ * t ^ e ≤ M * ‖(d : Ω)‖₊) : CoeffBounded A t M q := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  have hmem : ((e, 0) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal e := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp
  have hsum := coeff_mul A e q d
  rw [hqd, ← Finset.add_sum_erase _ _ hmem] at hsum
  simp only [coeff_zero_eq_self] at hsum
  have hrest : ‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).erase (e, 0),
      A.coeff p.1 q * A.coeff p.2 d‖₊ * t ^ e ≤ M * ‖(d : Ω)‖₊ := by
    apply nnnorm_sum_mul_le_of_forall_le
    intro p hp
    rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨hne, hpe⟩ := hp
    have h2 : 1 ≤ p.2 := by
      rcases Nat.eq_zero_or_pos p.2 with h0 | h0
      · exfalso; apply hne; ext <;> simp_all
      · exact h0
    have h1 : p.1 < e := by omega
    rw [nnnorm_mul, ← hpe, pow_add]
    calc ‖A.coeff p.1 q‖₊ * ‖A.coeff p.2 d‖₊ * (t ^ p.1 * t ^ p.2)
        = (‖A.coeff p.1 q‖₊ * t ^ p.1) * (‖A.coeff p.2 d‖₊ * t ^ p.2) := by ring
      _ ≤ M * ‖(d : Ω)‖₊ := mul_le_mul' (ih p.1 h1) (hd p.2 h2)
  have heq : A.coeff e q * (d : Ω) = A.coeff e n - ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).erase (e, 0),
      A.coeff p.1 q * A.coeff p.2 d := by rw [hsum]; ring
  have hCoeffMulBound : ‖A.coeff e q * (d : Ω)‖₊ * t ^ e ≤ M * ‖(d : Ω)‖₊ := by
    rw [heq]
    calc _ ≤ max ‖A.coeff e n‖₊ ‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).erase (e, 0),
          A.coeff p.1 q * A.coeff p.2 d‖₊ * t ^ e := by
          gcongr
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (by rw [nnnorm_neg])
      _ = max (‖A.coeff e n‖₊ * t ^ e) (‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).erase (e, 0),
          A.coeff p.1 q * A.coeff p.2 d‖₊ * t ^ e) := max_mul_of_nonneg _ _ zero_le
      _ ≤ _ := max_le (hn e) hrest
  have hdpos : 0 < ‖(d : Ω)‖₊ := nnnorm_pos.mpr hd0
  rw [nnnorm_mul, mul_right_comm] at hCoeffMulBound
  exact le_of_mul_le_mul_right hCoeffMulBound hdpos

theorem coeffBounded_quotient_of_coeffBounded (A : FormalFlow L) {t : ℝ≥0} {q d n : L} (hqd : q * d = n) (hd0 : (d : Ω) ≠ 0)
    (hd : CoeffBounded A t ‖(d : Ω)‖₊ d) (hn : CoeffBounded A t ‖(n : Ω)‖₊ n) : CoeffBounded A t ‖(q : Ω)‖₊ q := by
  refine coeffBounded_quotient_of_coeff_le A hqd hd0 (fun e _ => hd e) fun e => ?_
  have h' : (q : Ω) * d = n := by rw [← hqd]; push_cast; rfl
  rw [← nnnorm_mul, h']; exact hn e

theorem coeffBounded_inv (A : FormalFlow L) {t : ℝ≥0} {h : L} (hb : CoeffBounded A t 1 h) (h1 : ‖(h : Ω)‖₊ = 1)
    (hk : ‖algebraMap k Ω 1‖₊ ≤ 1) : CoeffBounded A t 1 h⁻¹ := by
  have hh0 : (h : Ω) ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
  have hL : h ≠ 0 := fun h' => hh0 (by simp [h'])
  refine coeffBounded_quotient_of_coeff_le A (n := algebraMap k L 1) (by simp [hL]) hh0 (fun e _ => h1 ▸ hb e) fun e => ?_
  rw [h1, mul_one]
  exact coeffBounded_algebraMap A t 1 hk e

theorem coeffBounded_one_mul_radius (A : FormalFlow L) {t M s : ℝ≥0} {f : L} (hf : CoeffBounded A t M f) (h0 : ‖(f : Ω)‖₊ ≤ 1)
    (hs : s ≤ 1) (hMs : M * s ≤ 1) : CoeffBounded A (t * s) 1 f := by
  intro e
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa [coeff_zero_eq_self] using h0
  · calc ‖A.coeff e f‖₊ * (t * s) ^ e = (‖A.coeff e f‖₊ * t ^ e) * s ^ e := by ring
      _ ≤ M * s ^ e := by gcongr; exact hf e
      _ ≤ M * s := by gcongr; exact pow_le_of_le_one zero_le hs he.ne'
      _ ≤ 1 := hMs

end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
