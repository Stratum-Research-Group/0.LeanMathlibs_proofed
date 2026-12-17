import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ShiftedPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (NormedField.valuation : Valuation Ω ℝ≥0)) Ω) (s₀ : ℝ)

def CoeffsMem (p : Polynomial Ω) : Prop := ∀ i, p.coeff i ∈ R

def IsUniformLimitOfPolynomials (F : Ω → Ω) : Prop :=
  ∀ ε > 0, ∃ p : Polynomial Ω, CoeffsMem R p ∧ ∀ b, ‖b‖ ≤ s₀ → ‖F b - p.eval b‖ ≤ ε

variable {R s₀}

theorem coeffsMem_iff_mem_lifts {p : Polynomial Ω} : CoeffsMem R p ↔ p ∈ Polynomial.lifts (R.val : R →+* Ω) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  exact ⟨fun h n => ⟨⟨_, h n⟩, rfl⟩, fun h n => by obtain ⟨c, hc⟩ := h n; rw [← hc]; exact c.2⟩

theorem CoeffsMem.add {p q : Polynomial Ω} (hp : CoeffsMem R p) (hq : CoeffsMem R q) : CoeffsMem R (p + q) :=
  coeffsMem_iff_mem_lifts.2 (add_mem (coeffsMem_iff_mem_lifts.1 hp) (coeffsMem_iff_mem_lifts.1 hq))

theorem CoeffsMem.mul {p q : Polynomial Ω} (hp : CoeffsMem R p) (hq : CoeffsMem R q) : CoeffsMem R (p * q) :=
  coeffsMem_iff_mem_lifts.2 (mul_mem (coeffsMem_iff_mem_lifts.1 hp) (coeffsMem_iff_mem_lifts.1 hq))

theorem CoeffsMem.neg {p : Polynomial Ω} (hp : CoeffsMem R p) : CoeffsMem R (-p) := fun i => by
  rw [coeff_neg]; exact neg_mem (hp i)

theorem coeffsMem_C {c : Ω} (hc : c ∈ R) : CoeffsMem R (C c) := fun i => by
  rw [coeff_C]; split_ifs
  · exact hc
  · exact zero_mem _

theorem coeffsMem_X : CoeffsMem R (X : Polynomial Ω) := fun i => by
  rw [coeff_X]; split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem norm_eval_le_one_of_coeffsMem {p : Polynomial Ω} (hR : ∀ f ∈ R, ‖f‖ ≤ 1) (hp : CoeffsMem R p) {b : Ω}
    (hb : ‖b‖ ≤ 1) : ‖p.eval b‖ ≤ 1 :=
  normValuation_le_one_iff.1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuation_eval_le_one (w := ValuationAtlases.normValuation Ω) (fun i => normValuation_le_one_iff.2 (hR _ (hp i)))
    (normValuation_le_one_iff.2 hb))

theorem norm_eval_sub_eval_le_of_coeffsMem {p : Polynomial Ω} (hR : ∀ f ∈ R, ‖f‖ ≤ 1) (hp : CoeffsMem R p) {a b : Ω}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖p.eval a - p.eval b‖ ≤ ‖a - b‖ :=
  normValuation_le_iff.1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuation_eval_sub_le (w := ValuationAtlases.normValuation Ω) (fun i => normValuation_le_one_iff.2 (hR _ (hp i)))
    (normValuation_le_one_iff.2 ha) (normValuation_le_one_iff.2 hb))

theorem approx_const {c : Ω} (hc : c ∈ R) : IsUniformLimitOfPolynomials R s₀ fun _ => c :=
  fun ε hε => ⟨C c, coeffsMem_C hc, fun b _ => by simpa using hε.le⟩

theorem approx_id : IsUniformLimitOfPolynomials R s₀ fun b => b :=
  fun ε hε => ⟨X, coeffsMem_X, fun b _ => by simpa using hε.le⟩

theorem approx_add {F G : Ω → Ω} (hF : IsUniformLimitOfPolynomials R s₀ F) (hG : IsUniformLimitOfPolynomials R s₀ G) :
    IsUniformLimitOfPolynomials R s₀ fun b => F b + G b := fun ε hε => by
  obtain ⟨p, hp, hp'⟩ := hF ε hε
  obtain ⟨q, hq, hq'⟩ := hG ε hε
  refine ⟨p + q, hp.add hq, fun b hb => ?_⟩
  rw [eval_add, add_sub_add_comm]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hp' b hb) (hq' b hb))

theorem isUniformLimitOfPolynomials_neg {F : Ω → Ω} (hF : IsUniformLimitOfPolynomials R s₀ F) : IsUniformLimitOfPolynomials R s₀ fun b => -F b := fun ε hε => by
  obtain ⟨p, hp, hp'⟩ := hF ε hε
  refine ⟨-p, hp.neg, fun b hb => ?_⟩
  rw [eval_neg, ← neg_sub', norm_neg]
  exact hp' b hb

theorem isUniformLimitOfPolynomials_sub {F G : Ω → Ω} (hF : IsUniformLimitOfPolynomials R s₀ F) (hG : IsUniformLimitOfPolynomials R s₀ G) :
    IsUniformLimitOfPolynomials R s₀ fun b => F b - G b := by
  simpa [sub_eq_add_neg] using approx_add hF (isUniformLimitOfPolynomials_neg hG)

theorem isUniformLimitOfPolynomials_mul (hR : ∀ f ∈ R, ‖f‖ ≤ 1) (hs : s₀ ≤ 1) {F G : Ω → Ω} (hF : IsUniformLimitOfPolynomials R s₀ F)
    (hG : IsUniformLimitOfPolynomials R s₀ G) (hF1 : ∀ b, ‖b‖ ≤ s₀ → ‖F b‖ ≤ 1) :
    IsUniformLimitOfPolynomials R s₀ fun b => F b * G b := fun ε hε => by
  obtain ⟨p, hp, hp'⟩ := hF ε hε
  obtain ⟨q, hq, hq'⟩ := hG ε hε
  refine ⟨p * q, hp.mul hq, fun b hb => ?_⟩
  have hq1 := norm_eval_le_one_of_coeffsMem hR hq (hb.trans hs)
  have e : F b * G b - (p * q).eval b = F b * (G b - q.eval b) + (F b - p.eval b) * q.eval b := by
    rw [eval_mul]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul (hF1 b hb) (hq' b hb) (norm_nonneg _) zero_le_one).trans (by simp)
  · rw [norm_mul]
    exact (mul_le_mul (hp' b hb) hq1 (norm_nonneg _) hε.le).trans (by simp)

theorem isUniformLimitOfPolynomials_of_uniform_approx {F : Ω → Ω} (h : ∀ ε > 0, ∃ G, IsUniformLimitOfPolynomials R s₀ G ∧ ∀ b, ‖b‖ ≤ s₀ → ‖F b - G b‖ ≤ ε) :
    IsUniformLimitOfPolynomials R s₀ F := fun ε hε => by
  obtain ⟨G, hG, hFG⟩ := h ε hε
  obtain ⟨p, hp, hp'⟩ := hG ε hε
  refine ⟨p, hp, fun b hb => ?_⟩
  rw [← sub_add_sub_cancel _ (G b)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hFG b hb) (hp' b hb))

theorem approx_congr {F G : Ω → Ω} (hF : IsUniformLimitOfPolynomials R s₀ F) (h : ∀ b, ‖b‖ ≤ s₀ → G b = F b) :
    IsUniformLimitOfPolynomials R s₀ G := fun ε hε => by
  obtain ⟨p, hp, hp'⟩ := hF ε hε
  exact ⟨p, hp, fun b hb => by rw [h b hb]; exact hp' b hb⟩

theorem isUniformLimitOfPolynomials_pow (hR : ∀ f ∈ R, ‖f‖ ≤ 1) (hs : s₀ ≤ 1) {F : Ω → Ω} (hF : IsUniformLimitOfPolynomials R s₀ F)
    (hF1 : ∀ b, ‖b‖ ≤ s₀ → ‖F b‖ ≤ 1) (n : ℕ) : IsUniformLimitOfPolynomials R s₀ fun b => F b ^ n := by
  induction n with
  | zero => simpa using approx_const (R := R) (s₀ := s₀) (one_mem R)
  | succ n ih => simpa [pow_succ, mul_comm] using isUniformLimitOfPolynomials_mul hR hs hF ih hF1

theorem isUniformLimitOfPolynomials_sum (hR : ∀ f ∈ R, ‖f‖ ≤ 1) {ι : Type*} (s : Finset ι) {F : ι → Ω → Ω}
    (hF : ∀ i ∈ s, IsUniformLimitOfPolynomials R s₀ (F i)) : IsUniformLimitOfPolynomials R s₀ fun b => ∑ i ∈ s, F i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_const (R := R) (s₀ := s₀) (zero_mem R)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact approx_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (NormedField.valuation : Valuation Ω ℝ≥0)) Ω} {s₀ : ℝ}

theorem norm_one_sub_eq_one {m : Ω} (hm : ‖m‖ < 1) : ‖1 - m‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : Ω)) (y := -m)
    (by rw [norm_neg, norm_one]; exact hm.ne')
  rw [← sub_eq_add_neg, norm_neg, norm_one, max_eq_left hm.le] at this
  exact this

theorem isUniformLimitOfPolynomials_inv (hR : ∀ f ∈ R, ‖f‖ ≤ 1) (hs : s₀ ≤ 1) {F : Ω → Ω} (hF : IsUniformLimitOfPolynomials R s₀ F) {h : Ω}
    (hhi : h⁻¹ ∈ R) (h1 : ‖h‖ = 1) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (hFc : ∀ b, ‖b‖ ≤ s₀ → ‖F b - h‖ ≤ c) : IsUniformLimitOfPolynomials R s₀ fun b => (F b)⁻¹ := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have hhi1 : ‖h⁻¹‖ = 1 := by rw [norm_inv, h1, inv_one]
  set m : Ω → Ω := fun b => 1 - h⁻¹ * F b with hm
  have hmc : ∀ b, ‖b‖ ≤ s₀ → ‖m b‖ ≤ c := fun b hb => by
    have : m b = h⁻¹ * (h - F b) := by simp only [hm]; field_simp
    rw [this, norm_mul, hhi1, one_mul, norm_sub_rev]
    exact hFc b hb
  have hma : IsUniformLimitOfPolynomials R s₀ m := isUniformLimitOfPolynomials_sub (approx_const (one_mem R))
    (isUniformLimitOfPolynomials_mul hR hs (approx_const hhi) hF fun _ _ => hhi1.le)
  refine isUniformLimitOfPolynomials_of_uniform_approx fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc
  refine ⟨fun b => h⁻¹ * ∑ n ∈ Finset.range N, m b ^ n, isUniformLimitOfPolynomials_mul hR hs (approx_const hhi)
    (isUniformLimitOfPolynomials_sum hR _ fun n _ => isUniformLimitOfPolynomials_pow hR hs hma (fun b hb => (hmc b hb).trans hc.le) n)
    (fun _ _ => hhi1.le), fun b hb => ?_⟩
  have hm1 : ‖m b‖ < 1 := (hmc b hb).trans_lt hc
  have h1m : (1 : Ω) - m b ≠ 0 := by
    intro e; have := norm_one_sub_eq_one hm1; rw [e, norm_zero] at this; exact zero_ne_one this
  have hF' : F b = h * (1 - m b) := by simp only [hm]; field_simp; ring
  have hgeom := geom_sum_mul (m b) N
  have e : (F b)⁻¹ - h⁻¹ * ∑ n ∈ Finset.range N, m b ^ n = h⁻¹ * (m b ^ N * (1 - m b)⁻¹) := by
    rw [hF']
    have hs' : ∑ n ∈ Finset.range N, m b ^ n = (1 - m b ^ N) * (1 - m b)⁻¹ := by
      field_simp
      linear_combination -hgeom
    rw [hs']
    field_simp
    ring
  rw [e, norm_mul, hhi1, one_mul, norm_mul, norm_inv, norm_one_sub_eq_one hm1, inv_one, mul_one, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hmc b hb) N).trans hN.le

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
