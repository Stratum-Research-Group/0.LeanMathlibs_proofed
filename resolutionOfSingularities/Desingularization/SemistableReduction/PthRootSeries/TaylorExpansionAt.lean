import Desingularization.SemistableReduction.PthRootSeries.PowSubRecursion
open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

def BoundedCoeffs {P : Type u} [NormedField P] (f : PowerSeries P) : Prop := ∃ B, ∀ n, ‖coeff n f‖ ≤ B

section
variable {P : Type u} [Field P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem natCast_choose_eq_zero_of_dvd {k n : ℕ} (hn : ¬ p ∣ n) (hk : p ∣ k) : ((k.choose n : ℕ) : P) = 0 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := k) (k := n)
  have hpos : 0 < n % p := Nat.pos_of_ne_zero (fun h0 => hn (Nat.dvd_of_mod_eq_zero h0))
  rw [Nat.mod_eq_zero_of_dvd hk, Nat.choose_eq_zero_of_lt hpos, zero_mul] at h
  rw [CharP.natCast_eq_natCast' P p h]; simp

theorem natCast_choose_mul_prime (a b : ℕ) : (((p * a).choose (p * b) : ℕ) : P) = (a.choose b : P) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * a) (k := p * b)
  rw [CharP.natCast_eq_natCast' P p h]
  simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.out.pos]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem summable_of_norm_le_geometric [CompleteSpace P] {t : ℕ → P} {B ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ l, ‖t l‖ ≤ B * ρ ^ l) : Summable t := by
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm
  intro ε hε
  set B' := max B 0 + 1
  have hB' : 0 < B' := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hB') hρ
  apply (Set.finite_Iio N).subset
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_Iio]
  by_contra hlt; push Not at hlt
  have : ‖t n‖ < ε := by
    calc ‖t n‖ ≤ B' * ρ ^ N :=
          (h n).trans (mul_le_mul (by simp [B']; linarith [le_max_left B 0])
            (pow_le_pow_of_le_one hρ0 hρ.le hlt) (by positivity) hB'.le)
      _ < ε := by rwa [lt_div_iff₀' hB'] at hN
  exact absurd hn (not_le.2 this)

theorem norm_choose_mul_coeff_mul_pow_le (c : P) (f : PowerSeries P) (m l : ℕ) :
    ‖(((l + m).choose m : ℕ) : P) * coeff (l + m) f * c ^ l‖ ≤ ‖coeff (l + m) f‖ * ‖c‖ ^ l := by
  rw [norm_mul, norm_mul, norm_pow]
  have := IsUltrametricDist.norm_natCast_le_one P ((l + m).choose m)
  have h0 : 0 ≤ ‖coeff (l + m) f‖ * ‖c‖ ^ l := by positivity
  nlinarith [norm_nonneg ((((l + m).choose m : ℕ) : P)), norm_nonneg (coeff (l + m) f),
    pow_nonneg (norm_nonneg c) l]

theorem summable_choose_mul_coeff_mul_pow [CompleteSpace P] {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : BoundedCoeffs f)
    (m : ℕ) : Summable fun l => (((l + m).choose m : ℕ) : P) * coeff (l + m) f * c ^ l := by
  obtain ⟨B, hB⟩ := hf
  exact summable_of_norm_le_geometric (norm_nonneg c) hc fun l =>
    (norm_choose_mul_coeff_mul_pow_le c f m l).trans (mul_le_mul_of_nonneg_right (hB _) (by positivity))

theorem norm_coeff_taylorExpansionAt_le {c : P} {f : PowerSeries P} {i : ℕ} {B s : ℝ} (hcs : ‖c‖ ≤ s)
    (hB : 0 ≤ B) (h : ∀ l, ‖coeff (l + i) f‖ * s ^ l ≤ B) : ‖coeff i (taylorExpansionAt c f)‖ ≤ B := by
  rw [taylorExpansionAt, coeff_mk]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB fun l => (norm_choose_mul_coeff_mul_pow_le c f i l).trans ((?_ : _ ≤ _).trans (h l))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcs l) (norm_nonneg _)

theorem boundedCoeffs_taylorExpansionAt {c : P} (hc : ‖c‖ ≤ 1) {f : PowerSeries P} (hf : BoundedCoeffs f) : BoundedCoeffs (taylorExpansionAt c f) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨max B 0, fun i => norm_coeff_taylorExpansionAt_le hc (le_max_right _ _) fun l => ?_⟩
  rw [one_pow, mul_one]; exact (hB _).trans (le_max_left _ _)

theorem taylorExpansionAt_zero (f : PowerSeries P) : taylorExpansionAt 0 f = f := by
  ext m
  rw [taylorExpansionAt, coeff_mk, tsum_eq_single 0 (fun l hl => by simp [zero_pow hl])]
  simp

theorem taylorExpansionAt_C (c a : P) : taylorExpansionAt c (C a) = C a := by
  ext m
  rw [taylorExpansionAt, coeff_mk, tsum_eq_single 0 (fun l hl => by
    rw [coeff_C, if_neg (by omega), mul_zero, zero_mul])]
  simp [coeff_C]

theorem taylorExpansionAt_C_mul (c a : P) (f : PowerSeries P) : taylorExpansionAt c (C a * f) = C a * taylorExpansionAt c f := by
  ext m
  simp only [taylorExpansionAt, coeff_mk, coeff_C_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun l => by ring

variable [CompleteSpace P]

theorem taylorExpansionAt_add {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : BoundedCoeffs f) (hg : BoundedCoeffs g) :
    taylorExpansionAt c (f + g) = taylorExpansionAt c f + taylorExpansionAt c g := by
  ext m
  simp only [taylorExpansionAt, coeff_mk, map_add]
  rw [← (summable_choose_mul_coeff_mul_pow hc hf m).tsum_add (summable_choose_mul_coeff_mul_pow hc hg m)]
  exact tsum_congr fun l => by ring

theorem taylorExpansionAt_sub {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : BoundedCoeffs f) (hg : BoundedCoeffs g) :
    taylorExpansionAt c (f - g) = taylorExpansionAt c f - taylorExpansionAt c g := by
  ext m
  simp only [taylorExpansionAt, coeff_mk, map_sub]
  rw [← (summable_choose_mul_coeff_mul_pow hc hf m).tsum_sub (summable_choose_mul_coeff_mul_pow hc hg m)]
  exact tsum_congr fun l => by ring

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ)
  [hp : Fact p.Prime] [CharP P p]

theorem natCast_pow_char (n : ℕ) : ((n : P)) ^ p = n := by
  have := map_natCast (frobenius P p) n; rwa [frobenius_def] at this

theorem taylorExpansionAt_pow_char {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : BoundedCoeffs f) :
    taylorExpansionAt c (f ^ p) = (taylorExpansionAt c f) ^ p := by
  have hp0 := hp.out.pos
  ext n
  rw [coeff_pow_char p]
  simp only [taylorExpansionAt, coeff_mk, coeff_pow_char p]
  split_ifs with hn
  · obtain ⟨n', rfl⟩ := hn
    rw [Nat.mul_div_cancel_left _ hp0]
    set t : ℕ → P := fun l => (((l + n').choose n' : ℕ) : P) * coeff (l + n') f * c ^ l with ht
    have hsum : Summable t := summable_choose_mul_coeff_mul_pow hc hf n'
    have hcont : Continuous (frobenius P p) := by
      have : (⇑(frobenius P p)) = fun x => x ^ p := funext fun x => frobenius_def p x
      rw [this]; exact continuous_pow p
    have e1 := hsum.map_tsum (frobenius P p) hcont
    simp only [frobenius_def] at e1
    rw [e1]
    have hinj : Function.Injective fun l : ℕ => p * l := fun a b h => Nat.eq_of_mul_eq_mul_left hp0 h
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun l => ?_
      simp only [t]
      rw [← mul_add, if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp0, natCast_choose_mul_prime p,
        mul_pow, mul_pow, natCast_pow_char p, ← pow_mul, mul_comm l p]
    · intro l hl
      simp only [Function.mem_support] at hl
      have : p ∣ l + p * n' := by
        by_contra h; rw [if_neg h] at hl; simp at hl
      obtain ⟨q, hq⟩ := (Nat.dvd_add_left (dvd_mul_right p n')).1 this
      exact ⟨q, hq.symm⟩
  · have : ∀ l, (((l + n).choose n : ℕ) : P) * (if p ∣ l + n then coeff ((l + n) / p) f ^ p else 0) *
        c ^ l = 0 := by
      intro l
      split_ifs with h
      · rw [natCast_choose_eq_zero_of_dvd p hn h]; ring
      · ring
    simp only [this, tsum_zero]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc
