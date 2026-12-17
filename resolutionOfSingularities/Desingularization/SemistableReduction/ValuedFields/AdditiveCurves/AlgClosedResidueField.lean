import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ClopenSpectrum

theorem isAlgClosed_residueField {A : Type u} [CommRing A] (x : A → ℝ) (hmul : ∀ a b, x (a * b) = x a * x b)
    (hadd : ∀ a b, x (a + b) ≤ max (x a) (x b)) (h1 : x 1 = 1) (h0 : x 0 = 0)
    (hnn : ∀ z, 0 ≤ x z) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (ψ : A →+* K),
      ∀ z, ‖ψ z‖ = x z := by
  let v : Valuation A ℝ≥0 :=
    { toFun := fun z => (x z).toNNReal
      map_zero' := by simp [h0]
      map_one' := by simp [h1]
      map_mul' := fun a b => by rw [hmul, Real.toNNReal_mul (hnn a)]
      map_add_le_max' := fun a b =>
        (Real.toNNReal_le_toNNReal (hadd a b)).trans_eq
          (Monotone.map_max (fun _ _ h => Real.toNNReal_mono h)) }
  have hv : ∀ z, (v z : ℝ) = x z := fun z => Real.coe_toNNReal _ (hnn z)
  let R := A ⧸ v.supp
  let v' : Valuation R ℝ≥0 := v.onQuot le_rfl
  have hv' : ∀ z, v' (Ideal.Quotient.mk v.supp z) = v z := fun z => rfl
  let F := FractionRing R
  have hS : nonZeroDivisors R ≤ v'.supp.primeCompl := by
    intro r hr hsupp
    have h0 : v'.supp = 0 := Valuation.supp_quot_supp v
    rw [h0] at hsupp
    exact nonZeroDivisors.ne_zero hr hsupp
  let w : Valuation F ℝ≥0 := v'.extendToLocalization hS F
  have hw : ∀ r, w (algebraMap R F r) = v' r := fun r =>
    Valuation.extendToLocalization_apply_map_apply v' hS F r
  let av : AbsoluteValue F ℝ :=
    { toFun := fun a => (w a : ℝ)
      map_mul' := fun a b => by simp
      nonneg' := fun a => (w a).2
      eq_zero' := fun a => by
        simp only [NNReal.coe_eq_zero]
        exact Valuation.zero_iff w
      add_le' := fun a b => by
        have := w.map_add a b
        have h2 : (w (a + b) : ℝ) ≤ max (w a : ℝ) (w b : ℝ) := by
          rw [← NNReal.coe_max]; exact_mod_cast this
        exact h2.trans (max_le_add_of_nonneg (w a).2 (w b).2) }
  let ψ : A →+* WithAbs av :=
    ((WithAbs.equiv av).symm.toRingHom.comp (algebraMap R F)).comp (Ideal.Quotient.mk v.supp)
  have hψ : ∀ z, ‖ψ z‖ = x z := by
    intro z
    rw [WithAbs.norm_eq_apply_ofAbs]
    show (w _ : ℝ) = x z
    simp only [ψ, RingHom.comp_apply]
    have : ((WithAbs.equiv av).symm.toRingHom (algebraMap R F (Ideal.Quotient.mk v.supp z))).ofAbs
        = algebraMap R F (Ideal.Quotient.mk v.supp z) := rfl
    rw [this, hw, hv', hv]
  have hum : IsUltrametricDist (WithAbs av) := by
    refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => ?_
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    show (w _ : ℝ) ≤ max (w _ : ℝ) (w _ : ℝ)
    rw [← NNReal.coe_max]
    exact_mod_cast w.map_add _ _
  exact ⟨WithAbs av, inferInstance, hum, ψ, hψ⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ClopenSpectrum
