import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RingSeminormConditions
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.CompositumNorm
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Amalgamation

noncomputable def valuationOf {T : Type*} [CommRing T] {ν μ : T → ℝ} (h : RingSeminormConditions ν μ)
    (hm : ∀ x y, μ (x * y) = μ x * μ y) : Valuation T ℝ≥0 where
  toFun x := (μ x).toNNReal
  map_zero' := by simp [h.zero]
  map_one' := by simp [h.one]
  map_mul' x y := by rw [hm, Real.toNNReal_mul (h.nonneg x)]
  map_add_le_max' x y := by
    rcases le_max_iff.1 (h.add x y) with h1 | h1
    · exact le_max_of_le_left (Real.toNNReal_le_toNNReal h1)
    · exact le_max_of_le_right (Real.toNNReal_le_toNNReal h1)

theorem valuationOf_apply {T : Type*} [CommRing T] {ν μ : T → ℝ} (h : RingSeminormConditions ν μ)
    (hm : ∀ x y, μ (x * y) = μ x * μ y) (x : T) : (valuationOf h hm x : ℝ) = μ x :=
  Real.coe_toNNReal _ (h.nonneg x)

theorem exists_valued_field {T : Type u} [CommRing T] (w : Valuation T ℝ≥0) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (φ : T →+* K),
      ∀ x, ‖φ x‖ = (w x : ℝ) := by
  set D := T ⧸ w.supp
  set w' : Valuation D ℝ≥0 := w.onQuot le_rfl with hw'
  have hS : nonZeroDivisors D ≤ w'.supp.primeCompl := by
    intro s hs
    change s ∉ w'.supp
    rw [hw', Valuation.supp_quot_supp]
    intro h0
    exact nonZeroDivisors.ne_zero hs h0
  set w'' := w'.extendToLocalization hS (FractionRing D)
  refine ⟨Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion.BaseField w'', inferInstance, inferInstance,
    (WithAbs.equiv _).symm.toRingHom.comp ((algebraMap D (FractionRing D)).comp
      (Ideal.Quotient.mk _)), fun x => ?_⟩
  rw [Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion.norm_base_field]
  change ((w'' (algebraMap D (FractionRing D) (Ideal.Quotient.mk _ x)) : ℝ≥0) : ℝ) = w x
  rw [Valuation.extendToLocalization_apply_map_apply]
  have := congrArg (fun v : Valuation T ℝ≥0 => v x) (Valuation.onQuot_comap_eq w (le_refl w.supp))
  rw [Valuation.comap_apply] at this
  rw [hw', this]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Amalgamation
