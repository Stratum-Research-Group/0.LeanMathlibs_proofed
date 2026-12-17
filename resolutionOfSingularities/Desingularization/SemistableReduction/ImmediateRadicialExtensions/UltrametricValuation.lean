import Desingularization.CompleteValuedFields.BoundedUltrametricSeminorm
import Desingularization.SemistableReduction.AbhyankarInequality.SpectralValuation
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.IsometricAmalgamation

noncomputable def toValuation {T : Type*} [CommRing T] {ν μ : T → ℝ} (h : Desingularization.NonarchimedeanAnalysis.Amalgamation.IsBoundedUltrametricSeminorm ν μ)
    (hm : ∀ x y, μ (x * y) = μ x * μ y) : Valuation T ℝ≥0 where
  toFun x := (μ x).toNNReal
  map_zero' := by simp [h.zero]
  map_one' := by simp [h.one]
  map_mul' x y := by rw [hm, Real.toNNReal_mul (h.nonneg x)]
  map_add_le_max' x y := by
    rcases le_max_iff.1 (h.add x y) with h1 | h1
    · exact le_max_of_le_left (Real.toNNReal_le_toNNReal h1)
    · exact le_max_of_le_right (Real.toNNReal_le_toNNReal h1)

theorem toValuation_apply {T : Type*} [CommRing T] {ν μ : T → ℝ} (h : Desingularization.NonarchimedeanAnalysis.Amalgamation.IsBoundedUltrametricSeminorm ν μ)
    (hm : ∀ x y, μ (x * y) = μ x * μ y) (x : T) : (toValuation h hm x : ℝ) = μ x :=
  Real.coe_toNNReal _ (h.nonneg x)

theorem exists_ultrametric_field_of_valuation {T : Type u} [CommRing T] (w : Valuation T ℝ≥0) :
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
  refine ⟨Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension.ValuedWithAbs w'', inferInstance, inferInstance,
    (WithAbs.equiv _).symm.toRingHom.comp ((algebraMap D (FractionRing D)).comp
      (Ideal.Quotient.mk _)), fun x => ?_⟩
  rw [Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension.norm_valuedWithAbs]
  change ((w'' (algebraMap D (FractionRing D) (Ideal.Quotient.mk _ x)) : ℝ≥0) : ℝ) = w x
  rw [Valuation.extendToLocalization_apply_map_apply]
  have key := congrArg (fun v : Valuation T ℝ≥0 => v x)
    (Valuation.onQuot_comap_eq w (le_refl w.supp))
  rw [Valuation.comap_apply] at key
  rw [hw', key]

end Desingularization.SemistableReduction.AlgClosedValuedFields.IsometricAmalgamation
