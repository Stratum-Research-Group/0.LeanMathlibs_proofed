import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.InitialForms
import Mathlib.Data.NNReal.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.GaussNorms
section

open NNReal

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.RankOneNorm (K : Type*) [CommRing K] where
  value : K → ℝ≥0
  value_mul : ∀ x y, value (x * y) = value x * value y
  value_add_le_max : ∀ x y, value (x + y) ≤ max (value x) (value y)
  value_eq_zero_iff : ∀ x, value x = 0 ↔ x = 0
  value_le_one : ∀ x, value x ≤ 1
  value_one : value 1 = 1
  dvd_of_value_le : ∀ x y, value x ≤ value y → ∃ c, x = y * c

variable {K : Type*} [CommRing K] [IsDomain K] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.RankOneNorm K) {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.RankOneNorm.value_zero : V.value 0 = 0 := (V.value_eq_zero_iff 0).2 rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.RankOneNorm.value_pow (x : K) (k : ℕ) : V.value (x ^ k) = V.value x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, V.value_one]
  | succ k ih => rw [pow_succ, V.value_mul, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.RankOneNorm.value_pos {x : K} (hx : x ≠ 0) : 0 < V.value x :=
  pos_iff_ne_zero.2 fun h => hx ((V.value_eq_zero_iff x).1 h)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm (f : MvPolynomial (Fin n) K) : ℝ≥0 := f.support.sup fun β => V.value (f.coeff β)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.value_coeff_le_gaussNorm (f : MvPolynomial (Fin n) K) (β : Fin n →₀ ℕ) : V.value (f.coeff β) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V f := by
  by_cases h : β ∈ f.support
  · exact Finset.le_sup (f := fun β => V.value (f.coeff β)) h
  · rw [MvPolynomial.notMem_support_iff.1 h, V.value_zero]
    exact zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm_le {f : MvPolynomial (Fin n) K} {r : ℝ≥0} (h : ∀ β, V.value (f.coeff β) ≤ r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V f ≤ r :=
  Finset.sup_le fun β _ => h β

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_value_coeff_eq_gaussNorm {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) : ∃ α, V.value (f.coeff α) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V f := by
  obtain ⟨α, -, hα⟩ := Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.2 hf)
    (fun β => V.value (f.coeff β))
  exact ⟨α, hα.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm_pos {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V f := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 hf
  exact lt_of_lt_of_le (V.value_pos hβ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.value_coeff_le_gaussNorm V f β)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.openUnitIdeal : Ideal K where
  carrier := {x | V.value x < 1}
  zero_mem' := by
    show V.value 0 < 1
    rw [V.value_zero]
    exact zero_lt_one
  add_mem' := fun {x y} hx hy => lt_of_le_of_lt (V.value_add_le_max x y) (max_lt hx hy)
  smul_mem' := fun c x hx => by
    show V.value (c * x) < 1
    rw [V.value_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.value_le_one c)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.mem_openUnitIdeal {x : K} : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.openUnitIdeal V ↔ V.value x < 1 := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.openUnitIdeal_isPrime : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.openUnitIdeal V).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.mem_openUnitIdeal, V.value_one]
    exact lt_irrefl 1
  · intro x y hxy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.mem_openUnitIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.mem_openUnitIdeal]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.mem_openUnitIdeal, V.value_mul] at hxy
    by_contra h
    push Not at h
    rw [le_antisymm (V.value_le_one x) h.1, le_antisymm (V.value_le_one y) h.2, one_mul] at hxy
    exact lt_irrefl 1 hxy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_map_coeff {R S : Type*} [CommSemiring R] [CommSemiring S] (h : R → S) (h0 : h 0 = 0)
    (f : MvPolynomial (Fin n) R) : ∃ f' : MvPolynomial (Fin n) S, ∀ γ, f'.coeff γ = h (f.coeff γ) := by
  classical
  refine ⟨∑ β ∈ f.support, MvPolynomial.monomial β (h (f.coeff β)), fun γ => ?_⟩
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hγ
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 hγ, h0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_primitive_factor {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    ∃ (a : K) (f' : MvPolynomial (Fin n) K) (α : Fin n →₀ ℕ),
      V.value a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V f ∧ f = MvPolynomial.C a * f' ∧ f'.coeff α = 1 := by
  classical
  obtain ⟨α, hα⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_value_coeff_eq_gaussNorm V hf
  set a := f.coeff α with ha_def
  have ha : a ≠ 0 := fun h => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm_pos V hf).ne' (by rw [← hα, h, V.value_zero])
  let h : K → K := fun x => if hx : V.value x ≤ V.value a then Classical.choose (V.dvd_of_value_le x a hx) else 0
  have hspec : ∀ x, V.value x ≤ V.value a → x = a * h x := fun x hx => by
    simp only [h, dif_pos hx]
    exact Classical.choose_spec (V.dvd_of_value_le x a hx)
  have h0 : h 0 = 0 := by
    have := hspec 0 (by rw [V.value_zero]; exact zero_le)
    exact (mul_eq_zero.1 this.symm).resolve_left ha
  obtain ⟨f', hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_map_coeff h h0 f
  refine ⟨a, f', α, hα, ?_, ?_⟩
  · ext β
    rw [MvPolynomial.coeff_C_mul, hc]
    exact hspec _ (by rw [hα]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.value_coeff_le_gaussNorm V f β)
  · rw [hc]
    have e : a * h a = a * 1 := by rw [mul_one]; exact (hspec a le_rfl).symm
    exact mul_left_cancel₀ ha e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm_mul_gaussNorm_le {f g : MvPolynomial (Fin n) K} (hf : f ≠ 0) (hg : g ≠ 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V f * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V g ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V (f * g) := by
  obtain ⟨a, f', α, ha, hfa, hα⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_primitive_factor V hf
  obtain ⟨b, g', β, hb, hgb, hβ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_primitive_factor V hg
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.openUnitIdeal_isPrime V
  let π := Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.openUnitIdeal V)
  have hf' : MvPolynomial.map π f' ≠ 0 := fun h => by
    have := congrArg (MvPolynomial.coeff α) h
    rw [MvPolynomial.coeff_map, hα, map_one, MvPolynomial.coeff_zero_apply] at this
    exact one_ne_zero this
  have hg' : MvPolynomial.map π g' ≠ 0 := fun h => by
    have := congrArg (MvPolynomial.coeff β) h
    rw [MvPolynomial.coeff_map, hβ, map_one, MvPolynomial.coeff_zero_apply] at this
    exact one_ne_zero this
  have hprod : MvPolynomial.map π (f' * g') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hf' hg'
  obtain ⟨γ, hγ⟩ : ∃ γ, (f' * g').coeff γ ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.openUnitIdeal V := by
    by_contra h
    push Not at h
    apply hprod
    ext γ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact h γ
  have h1 : V.value ((f' * g').coeff γ) = 1 := le_antisymm (V.value_le_one _) (not_lt.1 hγ)
  have e : f * g = MvPolynomial.C (a * b) * (f' * g') := by rw [hfa, hgb, map_mul]; ring
  calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V f * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V g = V.value a * V.value b := by rw [ha, hb]
    _ = V.value ((f * g).coeff γ) := by rw [e, MvPolynomial.coeff_C_mul, V.value_mul, V.value_mul, h1, mul_one]
    _ ≤ _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.value_coeff_le_gaussNorm V _ γ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm_mul_gaussNorm_pow_le {c t : MvPolynomial (Fin n) K} (hc : c ≠ 0) (ht : t ≠ 0) (k : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V c * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V t ^ k ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm V (c * t ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right ih zero_le)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.gaussNorm_mul_gaussNorm_le V (mul_ne_zero hc (pow_ne_zero k ht)) ht)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_of_forall_mul_pow_le_pow (c a b : ℝ) (hc : 0 < c) (hb : 0 < b) (h : ∀ k : ℕ, c * a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  set s := a / b - 1 with hs_def
  have hs : 0 < s := by rw [hs_def, sub_pos, one_lt_div hb]; exact hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (c * s))
  have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ s) k
  have e : 1 + s = a / b := by rw [hs_def]; ring
  rw [e, div_pow] at h1
  have hbk : 0 < b ^ k := pow_pos hb k
  have h3 : c * (a ^ k / b ^ k) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hbk]
    exact h k
  have h4 : 1 < c * (k * s) := by
    rw [div_lt_iff₀ (mul_pos hc hs)] at hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 hc.le
  nlinarith

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.GaussNorms
