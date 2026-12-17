import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ApproximableElements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra
namespace ApproximableElements
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def HasCoeffsIn (S : Set Ω) (p : Polynomial Ω) : Prop := ∀ i, p.coeff i ∈ S

section
variable {R₀ : Type*} [CommRing R₀] [Algebra R₀ Ω] {A : Subalgebra R₀ Ω}

theorem hasCoeffsIn_C {y : Ω} (hy : y ∈ A) : HasCoeffsIn A (C y) := fun i => by
  rw [coeff_C]; split_ifs
  · exact hy
  · exact A.zero_mem

theorem hasCoeffsIn_one : HasCoeffsIn A (1 : Polynomial Ω) := by
  rw [← C_1]; exact hasCoeffsIn_C A.one_mem

theorem hasCoeffsIn_X : HasCoeffsIn A (X : Polynomial Ω) := fun i => by
  rw [coeff_X]; split_ifs
  · exact A.one_mem
  · exact A.zero_mem

theorem hasCoeffsIn_add {p q : Polynomial Ω} (hp : HasCoeffsIn A p) (hq : HasCoeffsIn A q) : HasCoeffsIn A (p + q) := fun i => by
  rw [coeff_add]; exact add_mem (hp i) (hq i)

theorem hasCoeffsIn_neg {p : Polynomial Ω} (hp : HasCoeffsIn A p) : HasCoeffsIn A (-p) := fun i => by
  rw [coeff_neg]; exact neg_mem (hp i)

theorem hasCoeffsIn_sub {p q : Polynomial Ω} (hp : HasCoeffsIn A p) (hq : HasCoeffsIn A q) : HasCoeffsIn A (p - q) := by
  rw [sub_eq_add_neg]; exact hasCoeffsIn_add hp (hasCoeffsIn_neg hq)

theorem hasCoeffsIn_mul {p q : Polynomial Ω} (hp : HasCoeffsIn A p) (hq : HasCoeffsIn A q) : HasCoeffsIn A (p * q) := fun i => by
  rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem eval_mem_of_hasCoeffsIn {p : Polynomial Ω} (hp : HasCoeffsIn A p) {x : Ω} (hx : x ∈ A) : p.eval x ∈ A := by
  rw [eval_eq_sum_range]; exact sum_mem fun i _ => mul_mem (hp i) (pow_mem hx _)

theorem hasCoeffsIn_mono {A' : Subalgebra R₀ Ω} (h : A ≤ A') {p : Polynomial Ω} (hp : HasCoeffsIn A p) : HasCoeffsIn A' p :=
  fun i => h (hp i)

theorem exists_hasCoeffsIn_of_mem_sup_adjoin {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {x f : Ω} (hf : f ∈ A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {x}) :
    ∃ p : Polynomial Ω, HasCoeffsIn A p ∧ f = p.eval x := by
  let S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω :=
    { carrier := {f | ∃ p : Polynomial Ω, HasCoeffsIn A p ∧ f = p.eval x}
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩; exact ⟨p * q, hasCoeffsIn_mul hp hq, (eval_mul).symm⟩
      add_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩; exact ⟨p + q, hasCoeffsIn_add hp hq, (eval_add).symm⟩
      algebraMap_mem' := fun c => ⟨C (algebraMap k Ω c), hasCoeffsIn_C (A.algebraMap_mem c), by simp; rfl⟩ }
  have hle : A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {x} ≤ S := by
    refine sup_le (fun y hy => ⟨C y, hasCoeffsIn_C hy, by simp⟩) (Algebra.adjoin_le ?_)
    rintro _ rfl; exact ⟨X, hasCoeffsIn_X, by simp⟩
  exact hle hf

end

section
variable {F : IntermediateField k Ω} {t : Ω} (hG : IsGaussVariable w F t) (ht1 : w t = 1)
include hG

theorem eq_zero_of_eval_eq_zero {p : Polynomial Ω} (hp : HasCoeffsIn (F.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) p) (h0 : p.eval t = 0) : p = 0 := by
  ext i
  have h := hG.2 p hp i
  rw [h0, map_zero, nonpos_iff_eq_zero, mul_eq_zero] at h
  rcases h with h | h
  · simpa using h
  · exact absurd (pow_eq_zero_iff' |>.1 h).1 ((map_ne_zero w).2 hG.1)

include ht1

theorem valuation_coeff_le_eval {p : Polynomial Ω} (hp : HasCoeffsIn (F.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) p) (i : ℕ) : w (p.coeff i) ≤ w (p.eval t) := by
  have h := hG.2 p hp i; rwa [ht1, one_pow, mul_one] at h

theorem valuation_eval_le_eval_of_valuation_le_one {p : Polynomial Ω} (hp : HasCoeffsIn (F.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) p) {c : Ω} (hc : w c ≤ 1) :
    w (p.eval c) ≤ w (p.eval t) := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  calc w (p.coeff i) * w c ^ i ≤ w (p.coeff i) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ bot_le hc) bot_le
    _ = w (p.coeff i) := mul_one _
    _ ≤ _ := valuation_coeff_le_eval hG ht1 hp i

theorem exists_valuation_coeff_eq_eval {p : Polynomial Ω} (hp : HasCoeffsIn (F.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) p) : ∃ i, w (p.coeff i) = w (p.eval t) := by
  by_contra hc
  push Not at hc
  have hlt : ∀ i, w (p.coeff i) < w (p.eval t) := fun i => lt_of_le_of_ne (valuation_coeff_le_eval hG ht1 hp i) (hc i)
  have h0 : w (p.eval t) ≠ 0 := fun h => by have := hlt 0; rw [h] at this; exact not_lt_bot this
  have : w (p.eval t) < w (p.eval t) := by
    conv_lhs => rw [eval_eq_sum_range]
    refine Valuation.map_sum_lt _ h0 fun i _ => ?_
    rw [map_mul, map_pow, ht1, one_pow, mul_one]; exact hlt i
  exact lt_irrefl _ this

end

def IsRationalSpecialization (F : Set Ω) (t c f s : Ω) : Prop := ∃ n d : Polynomial Ω, HasCoeffsIn F n ∧ HasCoeffsIn F d ∧ d.eval t ≠ 0 ∧
  d.eval c ≠ 0 ∧ f = n.eval t / d.eval t ∧ s = n.eval c / d.eval c

section
variable {F : IntermediateField k Ω} {t c : Ω}

theorem isRationalSpecialization_unique (hG : IsGaussVariable w F t) {f s s' : Ω} (h : IsRationalSpecialization F t c f s) (h' : IsRationalSpecialization F t c f s') : s = s' := by
  obtain ⟨n, d, hn, hd, hdt, hdc, rfl, rfl⟩ := h
  obtain ⟨n', d', hn', hd', hdt', hdc', hf, rfl⟩ := h'
  have h0 : (n * d' - n' * d).eval t = 0 := by
    rw [eval_sub, eval_mul, eval_mul]
    rw [div_eq_div_iff hdt hdt'] at hf; rw [hf]; ring
  have hz := eq_zero_of_eval_eq_zero hG (hasCoeffsIn_sub (hasCoeffsIn_mul hn hd') (hasCoeffsIn_mul hn' hd)) h0
  have hc : (n * d' - n' * d).eval c = 0 := by rw [hz, eval_zero]
  rw [eval_sub, eval_mul, eval_mul, sub_eq_zero] at hc
  rw [div_eq_div_iff hdc hdc', hc]

theorem isRationalSpecialization_of_mem {y : Ω} (hy : y ∈ F) : IsRationalSpecialization F t c y y :=
  ⟨C y, 1, hasCoeffsIn_C (A := F.toSubalgebra) hy, hasCoeffsIn_one (A := F.toSubalgebra), by simp, by simp, by simp, by simp⟩

theorem isRationalSpecialization_add {f f' s s' : Ω} (h : IsRationalSpecialization F t c f s) (h' : IsRationalSpecialization F t c f' s') : IsRationalSpecialization F t c (f + f') (s + s') := by
  obtain ⟨n, d, hn, hd, hdt, hdc, rfl, rfl⟩ := h
  obtain ⟨n', d', hn', hd', hdt', hdc', rfl, rfl⟩ := h'
  refine ⟨n * d' + n' * d, d * d', hasCoeffsIn_add (hasCoeffsIn_mul hn hd') (hasCoeffsIn_mul hn' hd), hasCoeffsIn_mul (A := F.toSubalgebra) hd hd',
    by rw [eval_mul]; exact mul_ne_zero hdt hdt', by rw [eval_mul]; exact mul_ne_zero hdc hdc', ?_, ?_⟩
  · rw [eval_add, eval_mul, eval_mul, eval_mul]; field_simp
  · rw [eval_add, eval_mul, eval_mul, eval_mul]; field_simp

theorem isRationalSpecialization_mul {f f' s s' : Ω} (h : IsRationalSpecialization F t c f s) (h' : IsRationalSpecialization F t c f' s') : IsRationalSpecialization F t c (f * f') (s * s') := by
  obtain ⟨n, d, hn, hd, hdt, hdc, rfl, rfl⟩ := h
  obtain ⟨n', d', hn', hd', hdt', hdc', rfl, rfl⟩ := h'
  refine ⟨n * n', d * d', hasCoeffsIn_mul hn hn', hasCoeffsIn_mul (A := F.toSubalgebra) hd hd',
    by rw [eval_mul]; exact mul_ne_zero hdt hdt', by rw [eval_mul]; exact mul_ne_zero hdc hdc', ?_, ?_⟩
  · rw [eval_mul, eval_mul]; field_simp
  · rw [eval_mul, eval_mul]; field_simp

theorem isRationalSpecialization_neg {f s : Ω} (h : IsRationalSpecialization F t c f s) : IsRationalSpecialization F t c (-f) (-s) := by
  have := isRationalSpecialization_mul (isRationalSpecialization_of_mem (t := t) (c := c) (F := F) (neg_mem F.one_mem)) h
  simpa using this

theorem isRationalSpecialization_sub {f f' s s' : Ω} (h : IsRationalSpecialization F t c f s) (h' : IsRationalSpecialization F t c f' s') : IsRationalSpecialization F t c (f - f') (s - s') := by
  simpa [sub_eq_add_neg] using isRationalSpecialization_add h (isRationalSpecialization_neg h')

theorem isRationalSpecialization_pow {f s : Ω} (h : IsRationalSpecialization F t c f s) (n : ℕ) : IsRationalSpecialization F t c (f ^ n) (s ^ n) := by
  induction n with
  | zero => simpa using isRationalSpecialization_of_mem (t := t) (c := c) F.one_mem
  | succ n ih => rw [pow_succ, pow_succ]; exact isRationalSpecialization_mul ih h

theorem isRationalSpecialization_sum {ι : Type*} (s : Finset ι) (f g : ι → Ω) (h : ∀ i ∈ s, IsRationalSpecialization F t c (f i) (g i)) :
    IsRationalSpecialization F t c (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRationalSpecialization_of_mem (t := t) (c := c) F.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isRationalSpecialization_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isRationalSpecialization_eval {R S : Polynomial Ω} (h : ∀ i, IsRationalSpecialization F t c (R.coeff i) (S.coeff i)) {x y : Ω}
    (hxy : IsRationalSpecialization F t c x y) : IsRationalSpecialization F t c (R.eval x) (S.eval y) := by
  set n := max R.natDegree S.natDegree + 1
  rw [eval_eq_sum_range' (n := n) (by omega), eval_eq_sum_range' (n := n) (by omega)]
  exact isRationalSpecialization_sum _ _ _ fun i _ => isRationalSpecialization_mul (h i) (isRationalSpecialization_pow hxy i)

theorem isRationalSpecialization_derivative_coeff {R S : Polynomial Ω} (h : ∀ i, IsRationalSpecialization F t c (R.coeff i) (S.coeff i)) (i : ℕ) :
    IsRationalSpecialization F t c ((derivative R).coeff i) ((derivative S).coeff i) := by
  rw [coeff_derivative, coeff_derivative]
  refine isRationalSpecialization_mul (h _) ?_
  have : ((i : Ω) + 1) ∈ F := add_mem (_root_.natCast_mem F i) F.one_mem
  exact isRationalSpecialization_of_mem this

theorem isRationalSpecialization_div_eval {n d : Polynomial Ω} (hn : HasCoeffsIn (F.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) n) (hd : HasCoeffsIn (F.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) d)
    (hdt : d.eval t ≠ 0) (hgd : w (d.eval c) = w (d.eval t)) :
    IsRationalSpecialization F t c (n.eval t / d.eval t) (n.eval c / d.eval c) := by
  refine ⟨n, d, hn, hd, hdt, ?_, rfl, rfl⟩
  intro h0; rw [h0, map_zero] at hgd; exact (map_ne_zero w).2 hdt hgd.symm

theorem valuation_div_eval_eq {n d : Polynomial Ω} (hgn : w (n.eval c) = w (n.eval t)) (hgd : w (d.eval c) = w (d.eval t)) :
    w (n.eval c / d.eval c) = w (n.eval t / d.eval t) := by
  rw [map_div₀, map_div₀, hgn, hgd]

open Classical in
noncomputable def specialization (F : Set Ω) (t c f : Ω) : Ω := if h : ∃ s, IsRationalSpecialization F t c f s then h.choose else 0

theorem specialization_eq_of_isRationalSpecialization (hG : IsGaussVariable w F t) {f s : Ω} (h : IsRationalSpecialization F t c f s) : specialization F t c f = s := by
  have he : ∃ s, IsRationalSpecialization F t c f s := ⟨s, h⟩
  rw [specialization, dif_pos he]; exact isRationalSpecialization_unique hG he.choose_spec h

end
end ApproximableElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
