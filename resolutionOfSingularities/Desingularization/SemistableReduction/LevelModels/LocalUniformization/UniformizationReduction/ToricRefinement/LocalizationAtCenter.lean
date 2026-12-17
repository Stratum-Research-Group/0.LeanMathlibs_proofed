import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ToricRefinement.ToricRefinementDefs
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

variable (w) in
def localizationAtCenterSubalgebra (B : Subalgebra (groundValuationRing k w) Ω) : Subalgebra (groundValuationRing k w) Ω where
  carrier := localizationAtCenter w B
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb1, rfl⟩ ⟨c, hc, d, hd, hd1, rfl⟩
    exact ⟨a * c, mul_mem ha hc, b * d, mul_mem hb hd, by rw [map_mul, hb1, hd1, one_mul],
      div_mul_div_comm a b c d⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb1, rfl⟩ ⟨c, hc, d, hd, hd1, rfl⟩
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb1
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd1
    exact ⟨a * d + b * c, add_mem (mul_mem ha hd) (mul_mem hb hc), b * d, mul_mem hb hd,
      by rw [map_mul, hb1, hd1, one_mul], div_add_div a c hb0 hd0⟩
  algebraMap_mem' c := ⟨algebraMap (groundValuationRing k w) Ω c, B.algebraMap_mem c, 1, one_mem _, map_one w,
    (div_one _).symm⟩

theorem le_localizationAtCenterSubalgebra (B : Subalgebra (groundValuationRing k w) Ω) : B ≤ localizationAtCenterSubalgebra w B :=
  fun f hf => ⟨f, hf, 1, one_mem _, map_one w, (div_one f).symm⟩

theorem localizationAtCenterSubalgebra_mono {B B' : Subalgebra (groundValuationRing k w) Ω} (h : B ≤ B') : localizationAtCenterSubalgebra w B ≤ localizationAtCenterSubalgebra w B' := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem inv_mem_localizationAtCenterSubalgebra {B : Subalgebra (groundValuationRing k w) Ω} {e : Ω} (he : e ∈ localizationAtCenterSubalgebra w B) (h1 : w e = 1) :
    e⁻¹ ∈ localizationAtCenterSubalgebra w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := he
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem valuation_le_one_of_mem_localizationAtCenterSubalgebra {B : Subalgebra (groundValuationRing k w) Ω} (hB : ∀ f ∈ B, w f ≤ 1) : ∀ f ∈ localizationAtCenterSubalgebra w B, w f ≤ 1 := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  rw [map_div₀, h1, div_one]
  exact hB g hg

theorem valuation_algebraMap_groundValuationRing_le_one (c : groundValuationRing k w) : w (algebraMap (groundValuationRing k w) Ω c) ≤ 1 := c.2

theorem algebraMap_mem_of_valuation_le_one (S : Subalgebra (groundValuationRing k w) Ω) {c : k} (hc : w (algebraMap k Ω c) ≤ 1) :
    algebraMap k Ω c ∈ S :=
  S.algebraMap_mem (⟨c, hc⟩ : groundValuationRing k w)

variable (w) in
def valuationLeOneSubalgebra : Subalgebra (groundValuationRing k w) Ω where
  carrier := {f | w f ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := valuation_algebraMap_groundValuationRing_le_one c

variable (w) in
def subalgebraOfIntermediateField (K : IntermediateField k Ω) : Subalgebra (groundValuationRing k w) Ω where
  carrier := K
  mul_mem' ha hb := K.mul_mem ha hb
  add_mem' ha hb := K.add_mem ha hb
  algebraMap_mem' c := K.algebraMap_mem (c : k)

variable {K : IntermediateField k Ω}

theorem ring_eq_localizationAtCenter_affineModel (C : ValuationChart w K) : C.R = localizationAtCenterSubalgebra w C.aff.choose := SetLike.coe_injective C.aff.choose_spec.2

theorem affineModel_le_ring (C : ValuationChart w K) : C.aff.choose ≤ C.R := (le_localizationAtCenterSubalgebra _).trans (ring_eq_localizationAtCenter_affineModel C).ge

theorem valuation_le_one_of_mem_ring (C : ValuationChart w K) : ∀ f ∈ C.R, w f ≤ 1 := fun f hf =>
  valuation_le_one_of_mem_localizationAtCenterSubalgebra C.aff.choose_spec.1.2.1 f ((ring_eq_localizationAtCenter_affineModel C).le hf)

theorem mem_field_of_mem_affineModel (C : ValuationChart w K) : ∀ f ∈ C.aff.choose, f ∈ K := fun f hf =>
  (C.aff.choose_spec.1.2.2 f).2 ⟨f, hf, 1, one_mem _, (div_one f).symm⟩

theorem mem_field_of_mem_ring (C : ValuationChart w K) : ∀ f ∈ C.R, f ∈ K := by
  intro f hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := (ring_eq_localizationAtCenter_affineModel C).le hf
  exact K.div_mem (mem_field_of_mem_affineModel C g hg) (mem_field_of_mem_affineModel C h hh)

theorem valuation_eval_sub_eval_lt_one {P : Polynomial Ω} (hP : ∀ n, w (P.coeff n) ≤ 1) {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1)
    (hab : w (a - b) < 1) : w (P.eval a - P.eval b) < 1 := by
  have hpow : ∀ n : ℕ, w (a ^ n - b ^ n) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
      rw [e]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le ha).trans_lt ih
      · rw [map_mul, map_pow]
        exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hb)).trans_lt hab
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  exact w.map_sum_lt one_ne_zero fun i _ => by
    rw [← mul_sub, map_mul]
    exact (mul_le_of_le_one_left zero_le (hP i)).trans_lt (hpow i)

theorem valuation_eval_lt_one_and_derivative_eq_one_of_sub {P : Polynomial Ω} (hP : ∀ n, w (P.coeff n) ≤ 1) (hP' : ∀ n, w ((derivative P).coeff n) ≤ 1)
    {f f0 : Ω} (hf : w f ≤ 1) (hf0 : w f0 ≤ 1) (hd : w (f - f0) < 1) (h1 : w (P.eval f0) < 1)
    (h2 : w ((derivative P).eval f0) = 1) : w (P.eval f) < 1 ∧ w ((derivative P).eval f) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← sub_add_cancel (P.eval f) (P.eval f0)]
    exact (w.map_add _ _).trans_lt (max_lt (valuation_eval_sub_eval_lt_one hP hf hf0 hd) h1)
  · rw [← sub_add_cancel ((derivative P).eval f) ((derivative P).eval f0),
      w.map_add_eq_of_lt_right (by rw [h2]; exact valuation_eval_sub_eval_lt_one hP' hf hf0 hd), h2]

theorem valuation_aeval_le_one {s : ℕ} {W : Fin s → Ω} (hW : ∀ l, w (W l) ≤ 1) (Q : MvPolynomial (Fin s) (groundValuationRing k w)) :
    w (MvPolynomial.aeval W Q) ≤ 1 := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact valuation_algebraMap_groundValuationRing_le_one a
  | add p q hp hq => rw [map_add]; exact (w.map_add _ _).trans (max_le hp hq)
  | mul_X p n hp => rw [map_mul, MvPolynomial.aeval_X, map_mul]; exact mul_le_one' hp (hW n)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement
