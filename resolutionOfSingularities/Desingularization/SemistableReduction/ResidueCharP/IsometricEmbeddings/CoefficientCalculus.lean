import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.IsometricEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.MatchedRingHomExtension

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

section
variable {κ : Type u} [Field κ]

noncomputable abbrev single (g : ℝ) (a : κ) : RealHahnSeriesField κ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField.single g a
noncomputable abbrev C : κ →+* RealHahnSeriesField κ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField.C
noncomputable abbrev zeroSeries : RealHahnSeriesField κ := 0

@[simp] theorem coeff_zeroSeries (g : ℝ) : (zeroSeries : RealHahnSeriesField κ).coeff g = 0 := rfl
@[simp] theorem coeff_single_same (g : ℝ) (a : κ) : (single g a).coeff g = a :=
  HahnSeries.coeff_single_same g a
theorem coeff_single_of_ne {g h : ℝ} (hh : h ≠ g) (a : κ) : (single g a).coeff h = 0 :=
  HahnSeries.coeff_single_of_ne hh
theorem order_single {g : ℝ} {a : κ} (ha : a ≠ 0) : (single g a).order = g :=
  HahnSeries.order_single ha
@[simp] theorem coeff_C_zero (a : κ) : (C a).coeff 0 = a := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField.coeff_C_zero a
theorem coeff_C_of_ne {h : ℝ} (hh : h ≠ 0) (a : κ) : (C a).coeff h = 0 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField.coeff_C_of_ne hh a
theorem C_eq_single_zero (a : κ) : C a = single 0 a := rfl
theorem coeff_eq_zero_of_lt_order {x : RealHahnSeriesField κ} {g : ℝ} (h : g < x.order) : x.coeff g = 0 :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField.coeff_eq_zero_of_lt_order h
theorem order_le_of_coeff_ne_zero {x : RealHahnSeriesField κ} {g : ℝ} (h : x.coeff g ≠ 0) : x.order ≤ g :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField.order_le_of_coeff_ne_zero h
theorem coeff_order_ne_zero {x : RealHahnSeriesField κ} (hx : x ≠ zeroSeries) : x.coeff x.order ≠ 0 :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField.coeff_order_ne_zero hx
theorem leadingCoeff_eq_coeff_order (y : RealHahnSeriesField κ) : leadingCoeff y = y.coeff y.order := rfl
theorem leadingCoeff_ne_zero {y : RealHahnSeriesField κ} (hy : y ≠ 0) : leadingCoeff y ≠ 0 := RealHahnSeriesField.coeff_order_ne_zero hy
theorem leadingCoeff_mul (x y : RealHahnSeriesField κ) : leadingCoeff (x * y) = leadingCoeff x * leadingCoeff y := by
  have h := HahnSeries.leadingCoeff_mul (x := x.toHahnSeries) (y := y.toHahnSeries)
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at h
  exact h

theorem coeff_mul_of_coeff_eq_zero_below (x y : RealHahnSeriesField κ) (g g' : ℝ) (hx : ∀ h < g, x.coeff h = 0) (hy : ∀ h < g', y.coeff h = 0) :
    (∀ h < g + g', (x * y).coeff h = 0) ∧ (x * y).coeff (g + g') = x.coeff g * y.coeff g' := by
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨fun h _ => by rw [zero_mul]; rfl, by rw [zero_mul, RealHahnSeriesField.coeff_zero, RealHahnSeriesField.coeff_zero, zero_mul]⟩
  by_cases hy0 : y = 0
  · subst hy0
    exact ⟨fun h _ => by rw [mul_zero]; rfl, by rw [mul_zero, RealHahnSeriesField.coeff_zero, RealHahnSeriesField.coeff_zero, mul_zero]⟩
  have h1 : g ≤ x.order := (RealHahnSeriesField.le_order_iff hx0).2 hx
  have h2 : g' ≤ y.order := (RealHahnSeriesField.le_order_iff hy0).2 hy
  have hord := RealHahnSeriesField.order_mul hx0 hy0
  refine ⟨fun h hh => RealHahnSeriesField.coeff_eq_zero_of_lt_order (by rw [hord]; linarith), ?_⟩
  rcases h1.lt_or_eq with h1 | h1
  · rw [RealHahnSeriesField.coeff_eq_zero_of_lt_order h1, zero_mul]
    exact RealHahnSeriesField.coeff_eq_zero_of_lt_order (by rw [hord]; linarith)
  rcases h2.lt_or_eq with h2 | h2
  · rw [RealHahnSeriesField.coeff_eq_zero_of_lt_order h2, mul_zero]
    exact RealHahnSeriesField.coeff_eq_zero_of_lt_order (by rw [hord]; linarith)
  rw [h1, h2, ← hord]
  have := leadingCoeff_mul x y
  unfold leadingCoeff at this
  exact this
end

def ZeroAndOneEqSingle : Prop := ∀ (R : Type u) [Field R], (0 : RealHahnSeriesField R) = zeroSeries ∧ (1 : RealHahnSeriesField R) = single 0 1
theorem zeroAndOneEqSingle : ZeroAndOneEqSingle.{u} := fun _ _ => ⟨rfl, rfl⟩

def SingleMulSingle : Prop := ∀ (R : Type u) [Field R] (g h : ℝ) (a b : R),
    (single g a * single h b : RealHahnSeriesField R) = single (g + h) (a * b)
theorem singleMulSingle : SingleMulSingle.{u} := fun _ _ _ _ _ _ => HahnSeries.single_mul_single

def SingleMulCoeffAdd : Prop := ∀ (R : Type u) [Field R] (g h : ℝ) (a : R) (x : RealHahnSeriesField R),
    (single g a * x).coeff (g + h) = a * x.coeff h
theorem singleMulCoeffAdd : SingleMulCoeffAdd.{u} := by
  intro R _ g h a x
  have := HahnSeries.coeff_single_mul_add (r := a) (x := x.toHahnSeries) (a := h) (b := g)
  rw [add_comm g h]
  exact this

def CoeffAddOfCoeffEqZeroBelow : Prop := ∀ (R : Type u) [Field R] (x y : RealHahnSeriesField R) (g : ℝ), (∀ h < g, x.coeff h = 0) →
    (∀ h < g, y.coeff h = 0) →
    (∀ h < g, (x + y).coeff h = 0) ∧ (x + y).coeff g = x.coeff g + y.coeff g
theorem coeffAddOfCoeffEqZeroBelow : CoeffAddOfCoeffEqZeroBelow.{u} := fun _ _ x y g hx hy =>
  ⟨fun k hk => by rw [RealHahnSeriesField.coeff_add, hx k hk, hy k hk, add_zero], RealHahnSeriesField.coeff_add x y g⟩

def OrdAndLeadingCoeffOfMulAndAdd : Prop := ∀ (R : Type u) [Field R] (x y : RealHahnSeriesField R), x ≠ 0 → y ≠ 0 →
    x * y ≠ 0 ∧ (x * y).order = x.order + y.order ∧ leadingCoeff (x * y) = leadingCoeff x * leadingCoeff y ∧
    (x + y ≠ 0 → min x.order y.order ≤ (x + y).order) ∧
    (x.order = y.order → leadingCoeff x + leadingCoeff y ≠ 0 → x + y ≠ 0 ∧ (x + y).order = x.order ∧ leadingCoeff (x + y) = leadingCoeff x + leadingCoeff y)
theorem ordAndLeadingCoeffOfMulAndAdd : OrdAndLeadingCoeffOfMulAndAdd.{u} := by
  intro R _ x y hx hy
  have hmin : x + y ≠ 0 → min x.order y.order ≤ (x + y).order := fun h =>
    HahnSeries.min_order_le_order_add (x := x.toHahnSeries) (y := y.toHahnSeries) h
  refine ⟨mul_ne_zero hx hy, RealHahnSeriesField.order_mul hx hy, leadingCoeff_mul x y, hmin, fun he hl => ?_⟩
  have hc : (x + y).coeff x.order = leadingCoeff x + leadingCoeff y := by rw [RealHahnSeriesField.coeff_add, leadingCoeff_eq_coeff_order, leadingCoeff_eq_coeff_order, he]
  have hne : x + y ≠ 0 := fun h => hl (by rw [← hc, h]; rfl)
  have hord : (x + y).order = x.order := by
    refine le_antisymm (RealHahnSeriesField.order_le_of_coeff_ne_zero (by rw [hc]; exact hl)) ?_
    have := hmin hne
    rw [← he, min_self] at this
    exact this
  exact ⟨hne, hord, by rw [leadingCoeff_eq_coeff_order, hord, hc]⟩

def IsUltrametric : Prop := ∀ (κ : Type u) [Field κ], IsUltrametricDist (RealHahnSeriesField κ)
theorem isUltrametric : IsUltrametric.{u} := fun _ _ => inferInstance

def CoeffZeroIsResidueHom : Prop := ∀ (κ : Type u) [Field κ],
    (∀ x y : RealHahnSeriesField κ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (x + y).coeff 0 = x.coeff 0 + y.coeff 0 ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0) ∧
    (∀ x : RealHahnSeriesField κ, ‖x‖ ≤ 1 → (x.coeff 0 = 0 ↔ ‖x‖ < 1)) ∧ (1 : RealHahnSeriesField κ).coeff 0 = 1 ∧
    ∀ a : κ, (C a : RealHahnSeriesField κ).coeff 0 = a
theorem coeffZeroIsResidueHom : CoeffZeroIsResidueHom.{u} := by
  intro κ _
  refine ⟨fun x y hx hy => ⟨RealHahnSeriesField.coeff_add x y 0, ?_⟩, fun x hx => ?_, RealHahnSeriesField.coeff_C_zero 1,
    fun a => RealHahnSeriesField.coeff_C_zero a⟩
  · have := (coeff_mul_of_coeff_eq_zero_below x y 0 0 (RealHahnSeriesField.norm_le_one_iff.1 hx) (RealHahnSeriesField.norm_le_one_iff.1 hy)).2
    rwa [add_zero] at this
  · rw [RealHahnSeriesField.norm_lt_one_iff]
    constructor
    · intro h d hd
      rcases hd.lt_or_eq with hd | hd
      · exact RealHahnSeriesField.norm_le_one_iff.1 hx d hd
      · rw [hd]; exact h
    · intro h
      exact h 0 le_rfl

namespace NormCoefficientProperties
def LeadingCoeffMul : Prop := ∀ (κ : Type u) [Field κ] (x y : RealHahnSeriesField κ), leadingCoeff (x * y) = leadingCoeff x * leadingCoeff y
theorem leadingCoeffMul : LeadingCoeffMul.{u} := fun _ _ x y => leadingCoeff_mul x y
def CoeffOrdNeZero : Prop := ∀ (R : Type u) [Field R] (x : RealHahnSeriesField R), x ≠ 0 → x.coeff x.order ≠ 0
theorem coeffOrdNeZero : CoeffOrdNeZero.{u} := fun _ _ _ hx => RealHahnSeriesField.coeff_order_ne_zero hx
def NormLtExpNegIff : Prop := ∀ (κ : Type u) [Field κ] (x : RealHahnSeriesField κ) (g : ℝ),
    ‖x‖ < Real.exp (-g) ↔ ∀ h ≤ g, x.coeff h = 0
theorem normLtExpNegIff : NormLtExpNegIff.{u} := fun _ _ _ _ => RealHahnSeriesField.norm_lt_exp_iff
def ExpNegLeNormOfCoeffNeZero : Prop := ∀ (κ : Type u) [Field κ] (x : RealHahnSeriesField κ) (g : ℝ),
    x.coeff g ≠ 0 → Real.exp (-g) ≤ ‖x‖
theorem expNegLeNormOfCoeffNeZero : ExpNegLeNormOfCoeffNeZero.{u} :=
  fun _ _ _ _ h => RealHahnSeriesField.exp_le_norm_of_coeff_ne_zero h
end NormCoefficientProperties

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
