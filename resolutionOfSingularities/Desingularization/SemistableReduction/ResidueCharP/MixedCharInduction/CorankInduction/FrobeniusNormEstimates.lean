import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdditiveSystem
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.FrobeniusNorm
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions
section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_sub_le_max (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_lt_one_of_normValuation_lt_one {x : Ω} (h : normValuation Ω x < 1) : ‖x‖ < 1 := by
  have h' : ‖x‖₊ < 1 := h
  exact_mod_cast h'

theorem le_norm_of_norm_sub_lt {a b : Ω} {r : ℝ} (ha : r ≤ ‖a‖) (hab : ‖b - a‖ < r) : r ≤ ‖b‖ := by
  refine le_of_not_gt fun h => ?_
  have h1 : ‖a‖ ≤ max ‖b‖ ‖b - a‖ := by
    have := norm_sub_le_max b (b - a)
    rwa [sub_sub_cancel] at this
  exact absurd (lt_of_le_of_lt h1 (max_lt h hab)) (not_lt.2 ha)

theorem norm_add_pow_prime_pow_sub_le {p : ℕ} (hp : p.Prime) (D : ℕ) {B : ℝ} (a b : Ω) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(a + b) ^ p ^ D - (a ^ p ^ D + b ^ p ^ D)‖ ≤ ‖(p : Ω)‖ * B ^ p ^ D := by
  have hB : 0 ≤ B := (norm_nonneg a).trans ha
  rw [add_pow_prime_pow_eq hp a b D, add_sub_cancel_left, mul_assoc, mul_assoc, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (p : Ω))
  rw [← mul_assoc a b, Finset.mul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hB _) fun m hm => ?_
  obtain ⟨hm0, hm'⟩ := Finset.mem_Ioo.1 hm
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖a‖ * ‖b‖ * (‖a‖ ^ (m - 1) * ‖b‖ ^ (p ^ D - m - 1) * ‖(((p ^ D).choose m / p : ℕ) : Ω)‖)
      ≤ B * B * (B ^ (m - 1) * B ^ (p ^ D - m - 1) * 1) :=
        mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hB)
          (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) (pow_le_pow_left₀ (norm_nonneg _) hb _)
            (pow_nonneg (norm_nonneg _) _) (pow_nonneg hB _)) (IsUltrametricDist.norm_natCast_le_one Ω _) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hB _) (pow_nonneg hB _))) (by positivity) (mul_nonneg hB hB)
    _ = B ^ p ^ D := by
        have h2 : 2 + (m - 1 + (p ^ D - m - 1)) = p ^ D := by
          generalize p ^ D = q at hm' ⊢
          omega
        rw [mul_one, ← pow_add, ← pow_two, ← pow_add, h2]

theorem norm_sub_pow_prime_pow_sub_le {p : ℕ} (hp : p.Prime) (D : ℕ) {B : ℝ} (a b : Ω) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(a - b) ^ p ^ D - (a ^ p ^ D - b ^ p ^ D)‖ ≤ ‖(p : Ω)‖ * B ^ p ^ D := by
  have h := norm_add_pow_prime_pow_sub_le hp D (a - b) b ((norm_sub_le_max _ _).trans (max_le ha hb)) hb
  rw [sub_add_cancel] at h
  rw [← norm_neg]
  have e : -((a - b) ^ p ^ D - (a ^ p ^ D - b ^ p ^ D)) = a ^ p ^ D - ((a - b) ^ p ^ D + b ^ p ^ D) := by ring
  rw [e]; exact h

theorem norm_sum_pow_prime_pow_sub_le {p : ℕ} (hp : p.Prime) (D : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Ω) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖(∑ i ∈ s, f i) ^ p ^ D - ∑ i ∈ s, f i ^ p ^ D‖ ≤ ‖(p : Ω)‖ * B ^ p ^ D := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) ?_
  · rw [Finset.sum_empty, Finset.sum_empty, zero_pow (pow_pos hp.pos D).ne', sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hB _)
  · intro a s ha ih h
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := norm_add_pow_prime_pow_sub_le hp D (f a) (∑ i ∈ s, f i) (h a (Finset.mem_insert_self a s))
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have e : (f a + ∑ i ∈ s, f i) ^ p ^ D - (f a ^ p ^ D + ∑ i ∈ s, f i ^ p ^ D) =
        ((f a + ∑ i ∈ s, f i) ^ p ^ D - (f a ^ p ^ D + (∑ i ∈ s, f i) ^ p ^ D)) +
          ((∑ i ∈ s, f i) ^ p ^ D - ∑ i ∈ s, f i ^ p ^ D) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem norm_additiveSystem_le (p D : ℕ) {e : ℕ} (hp0 : 0 < p) (A : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1) {ρ : ℝ}
    (hρ : 1 < ρ) (x : Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ ρ) (l : Fin e) : ‖additiveSystemEval p D A x l‖ ≤ ρ ^ p ^ D := by
  have hpos : 0 < ρ ^ p ^ D := pow_pos (zero_lt_one.trans hρ) _
  refine norm_sum_le_of_forall_le _ _ hpos.le fun j _ => norm_sum_le_of_forall_le _ _ hpos.le fun i hi => ?_
  rw [norm_mul, norm_pow]
  have hle : ‖x j‖ ^ p ^ i ≤ ρ ^ p ^ D := by
      calc ‖x j‖ ^ p ^ i ≤ ρ ^ p ^ i := pow_le_pow_left₀ (norm_nonneg _) (hx j) _
        _ ≤ ρ ^ p ^ D := pow_le_pow_right₀ hρ.le (Nat.pow_le_pow_right hp0
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  calc ‖A l j i‖ * ‖x j‖ ^ p ^ i ≤ 1 * ρ ^ p ^ D := mul_le_mul (hA l j i) hle (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ = ρ ^ p ^ D := one_mul _

theorem norm_additiveSystem_sub_lt (p D : ℕ) (hp : p.Prime) (hp1 : ‖(p : Ω)‖ < 1) {e : ℕ} (A : Fin e → Fin e → ℕ → Ω)
    (hA : ∀ l j i, ‖A l j i‖ ≤ 1) {ρ : ℝ} (hρ : 1 < ρ) (x y : Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ ρ) (hy : ∀ j, ‖y j‖ ≤ ρ)
    (l : Fin e) : ‖additiveSystemEval p D A (x - y) l - (additiveSystemEval p D A x l - additiveSystemEval p D A y l)‖ < ρ ^ p ^ D := by
  have hpos : 0 < ρ ^ p ^ D := pow_pos (zero_lt_one.trans hρ) _
  have e1 : additiveSystemEval p D A (x - y) l - (additiveSystemEval p D A x l - additiveSystemEval p D A y l) =
      ∑ j, ∑ i ∈ Finset.range (D + 1), A l j i * ((x j - y j) ^ p ^ i - (x j ^ p ^ i - y j ^ p ^ i)) := by
    unfold additiveSystemEval
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply]; ring
  rw [e1]
  refine norm_sum_lt_of_forall_lt _ _ hpos fun j _ => norm_sum_lt_of_forall_lt _ _ hpos fun i hi => ?_
  rw [norm_mul]
  have hpi : 0 < ρ ^ p ^ i := pow_pos (zero_lt_one.trans hρ) _
  calc ‖A l j i‖ * ‖(x j - y j) ^ p ^ i - (x j ^ p ^ i - y j ^ p ^ i)‖ ≤ 1 * (‖(p : Ω)‖ * ρ ^ p ^ i) :=
        mul_le_mul (hA l j i) (norm_sub_pow_prime_pow_sub_le hp i _ _ (hx j) (hy j)) (norm_nonneg _) zero_le_one
    _ = ‖(p : Ω)‖ * ρ ^ p ^ i := one_mul _
    _ < ρ ^ p ^ i := mul_lt_of_lt_one_left hpi hp1
    _ ≤ ρ ^ p ^ D := pow_le_pow_right₀ hρ.le (Nat.pow_le_pow_right hp.pos
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
end

section
variable {R : Type*} [CommRing R] {e : ℕ}

noncomputable def mapCoeffsPow (q : ℕ) (P : MvPolynomial (Fin e) R) : MvPolynomial (Fin e) R :=
  ∑ d ∈ P.support, monomial d (P.coeff d ^ q)

theorem coeff_powCoeff {q : ℕ} (hq : q ≠ 0) (P : MvPolynomial (Fin e) R) (d : Fin e →₀ ℕ) :
    (mapCoeffsPow q P).coeff d = P.coeff d ^ q := by
  classical
  unfold mapCoeffsPow
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, zero_pow hq]

theorem eval₂_powCoeff {F : Type*} [CommRing F] (ι : R →+* F) (q : ℕ) (s : Fin e → F) (P : MvPolynomial (Fin e) R) :
    eval₂ ι (fun i => s i ^ q) (mapCoeffsPow q P) = ∑ d ∈ P.support, (ι (P.coeff d) * ∏ i, s i ^ d i) ^ q := by
  unfold mapCoeffsPow
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_pow, mul_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_eval₂_pow_sub_eval₂_powCoeff_le {p : ℕ} (hp : p.Prime) (D : ℕ) (ι : R →+* F) (s : Fin e → F) (P : MvPolynomial (Fin e) R)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ d ∈ P.support, ‖ι (P.coeff d) * ∏ i, s i ^ d i‖ ≤ B) :
    ‖eval₂ ι s P ^ p ^ D - eval₂ ι (fun i => s i ^ p ^ D) (mapCoeffsPow (p ^ D) P)‖ ≤ ‖(p : F)‖ * B ^ p ^ D := by
  rw [eval₂_powCoeff, eval₂_eq']
  exact norm_sum_pow_prime_pow_sub_le hp D _ _ hB h

theorem gaussBound_of_gaussBound_frobenius_pow (ι : R →+* F) {p : ℕ} (hp : p.Prime) (hp1 : ‖(p : F)‖ < 1) (D : ℕ) {s : Fin e → F} {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ i, ‖s i‖ ≤ r)
    (hG : ∀ (P : MvPolynomial (Fin e) R) d,
      ‖ι (P.coeff d)‖ * ∏ i, (r ^ p ^ D) ^ d i ≤ ‖eval₂ ι (fun i => s i ^ p ^ D) P‖)
    (P : MvPolynomial (Fin e) R) (d : Fin e →₀ ℕ) : ‖ι (P.coeff d)‖ * ∏ i, r ^ d i ≤ ‖eval₂ ι s P‖ := by
  have hq : p ^ D ≠ 0 := (pow_pos hp.pos D).ne'
  by_cases hd : d ∈ P.support
  swap
  · rw [notMem_support_iff.1 hd, map_zero, norm_zero, zero_mul]; exact norm_nonneg _
  obtain ⟨dm, hdm, hmax⟩ := P.support.exists_max_image (fun d => ‖ι (P.coeff d)‖ * ∏ i, r ^ d i) ⟨d, hd⟩
  set B := ‖ι (P.coeff dm)‖ * ∏ i, r ^ dm i with hBdef
  have hB0 : 0 ≤ B := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg hr _)
  refine (hmax d hd).trans ?_
  rcases hB0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  have hterm : ∀ d' ∈ P.support, ‖ι (P.coeff d') * ∏ i, s i ^ d' i‖ ≤ B := fun d' hd' => by
    refine le_trans ?_ (hmax d' hd')
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hs i) _
  have h1 := hG (mapCoeffsPow (p ^ D) P) dm
  have e3 : ∏ i, (r ^ p ^ D) ^ dm i = (∏ i, r ^ dm i) ^ p ^ D := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [coeff_powCoeff hq, map_pow, norm_pow, e3, ← mul_pow] at h1
  have h2 := norm_eval₂_pow_sub_eval₂_powCoeff_le hp D ι s P hB0 hterm
  have h3 : B ^ p ^ D ≤ ‖eval₂ ι s P ^ p ^ D‖ :=
    le_norm_of_norm_sub_lt h1 (lt_of_le_of_lt h2 (mul_lt_of_lt_one_left (pow_pos hpos _) hp1))
  rw [norm_pow] at h3
  exact (pow_le_pow_iff_left₀ hB0 (norm_nonneg _) hq).1 h3
end
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.FrobeniusNorm
