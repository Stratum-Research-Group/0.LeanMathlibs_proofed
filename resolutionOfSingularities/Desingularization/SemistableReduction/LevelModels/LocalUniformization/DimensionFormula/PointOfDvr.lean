import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped WithZero NNReal
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem one_lt_two_nnreal : (1 : ℝ≥0) < 2 := one_lt_two

section
variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A K] [IsFractionRing A K]

noncomputable def dvrValue (x : K) : ℝ :=
  ((WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal)
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K x) : ℝ≥0) : ℝ)

variable {A}

theorem dvrValue_mul (x y : K) : dvrValue (K := K) A (x * y) = dvrValue A x * dvrValue A y := by
  simp only [dvrValue, map_mul, NNReal.coe_mul]

theorem dvrValue_one : dvrValue (K := K) A 1 = 1 := by
  simp only [dvrValue, map_one, NNReal.coe_one]

theorem dvrValue_nonneg (x : K) : 0 ≤ dvrValue A x := NNReal.coe_nonneg _

theorem dvrValue_eq_zero_iff (x : K) : dvrValue A x = 0 ↔ x = 0 := by
  simp only [dvrValue, NNReal.coe_eq_zero, map_eq_zero]

theorem toReal_withZeroMulInt_base_two_le_of_le {a b : ℤᵐ⁰} (h : a ≤ b) :
    ((WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal) a : ℝ≥0) : ℝ) ≤
      ((WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal) b : ℝ≥0) : ℝ) :=
  NNReal.coe_le_coe.2 ((WithZeroMulInt.toNNReal_strictMono one_lt_two_nnreal).monotone h)

theorem dvrValue_add_le_max (x y : K) : dvrValue A (x + y) ≤ max (dvrValue A x) (dvrValue A y) := by
  have h := Valuation.map_add ((IsDiscreteValuationRing.maximalIdeal A).valuation K) x y
  rcases le_total ((IsDiscreteValuationRing.maximalIdeal A).valuation K x)
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K y) with h' | h'
  · rw [max_eq_right h'] at h
    exact (toReal_withZeroMulInt_base_two_le_of_le h).trans (le_max_right _ _)
  · rw [max_eq_left h'] at h
    exact (toReal_withZeroMulInt_base_two_le_of_le h).trans (le_max_left _ _)

theorem dvrValue_le_one_iff (x : K) : dvrValue A x ≤ 1 ↔ ∃ a : A, algebraMap A K a = x := by
  constructor
  · intro h
    apply IsDiscreteValuationRing.exists_lift_of_le_one
    have h' : WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal)
        ((IsDiscreteValuationRing.maximalIdeal A).valuation K x) ≤
        WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal) 1 := by
      rw [map_one]; exact_mod_cast h
    exact (WithZeroMulInt.toNNReal_strictMono one_lt_two_nnreal).le_iff_le.1 h'
  · rintro ⟨a, rfl⟩
    have := toReal_withZeroMulInt_base_two_le_of_le (valuation_le_one (K := K) (IsDiscreteValuationRing.maximalIdeal A) a)
    simpa [dvrValue] using this

noncomputable def pointOfDvr (hk : ∀ c : k, ∃ a : A, algebraMap A K a = algebraMap k K c) : SeminormPoint vk K where
  R := ⊤
  v := dvrValue A
  junk := fun _ hx => absurd Algebra.mem_top hx
  nonneg := dvrValue_nonneg
  one := dvrValue_one
  mul := fun x _ y _ => dvrValue_mul x y
  add := fun x _ y _ => dvrValue_add_le_max x y
  triv := Or.inr fun c hc => by
    have h1 := (dvrValue_le_one_iff (A := A) (algebraMap k K c)).2 (hk c)
    have h2 := (dvrValue_le_one_iff (A := A) (algebraMap k K c⁻¹)).2 (hk c⁻¹)
    have hm : dvrValue A (algebraMap k K c) * dvrValue A (algebraMap k K c⁻¹) = 1 := by
      rw [← dvrValue_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, dvrValue_one]
    have h0 := dvrValue_nonneg (A := A) (algebraMap k K c)
    exact le_antisymm h1 (by nlinarith [dvrValue_nonneg (A := A) (algebraMap k K c⁻¹)])
  supp := fun x _ => by
    rw [dvrValue_eq_zero_iff]
    exact ⟨fun h hu => hu.2.1 h, fun h => by by_contra h0; exact h ⟨Algebra.mem_top, h0, Algebra.mem_top⟩⟩

theorem pointOfDvr_support (hk : ∀ c : k, ∃ a : A, algebraMap A K a = algebraMap k K c) : (pointOfDvr (vk := vk) hk).R = ⊤ := rfl
theorem pointOfDvr_toFun (hk : ∀ c : k, ∃ a : A, algebraMap A K a = algebraMap k K c) (x : K) :
    (pointOfDvr (vk := vk) hk).v x = dvrValue A x := rfl
end

theorem mem_support_of_support_eq_top {w : SeminormPoint vk K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by rw [hw]; exact Algebra.mem_top

theorem hasCenter_of_subset_unitBall {w : SeminormPoint vk K} (hw : w.R = ⊤) {O : Set K} (hO : ∀ x, w.v x ≤ 1 ↔ x ∈ O)
    {R : Subalgebra vk.integer K} (hRO : (R : Set K) ⊆ O) (hnon : ∀ f ∈ R, ¬ IsUnitIn R f → f ≠ 0 → f⁻¹ ∉ O) :
    w.HasCenter R := by
  refine ⟨by rw [hw]; exact le_top, fun f hf => ⟨(hO f).2 (hRO hf), ?_⟩⟩
  have h1 : ∀ x : K, x ≠ 0 → w.v x * w.v x⁻¹ = 1 := fun x hx => by
    rw [← w.mul _ (mem_support_of_support_eq_top hw _) _ (mem_support_of_support_eq_top hw _), mul_inv_cancel₀ hx, w.one]
  constructor
  · intro hlt hu
    have h2 := (hO _).2 (hRO hu.2.2)
    have h3 := h1 f hu.2.1
    nlinarith [w.nonneg f, w.nonneg f⁻¹]
  · intro hu
    by_cases h0 : f = 0
    · subst h0
      have : w.v 0 = 0 := (w.supp 0 (mem_support_of_support_eq_top hw 0)).2 (fun h => h.2.1 rfl)
      rw [this]; norm_num
    · have hgt : 1 < w.v f⁻¹ := lt_of_not_ge fun h => hnon f hf hu h0 ((hO _).1 h)
      have h3 := h1 f h0
      nlinarith [w.nonneg f, w.nonneg f⁻¹]

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest
