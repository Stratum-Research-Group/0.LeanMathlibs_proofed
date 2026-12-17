import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CompletedAlgebraicClosure

open NNReal

variable {N : ℕ} (w : MvPolynomial (Fin N) ℤ → ℝ≥0) (hw : IsMulUltrametricSeminorm w)

def toValuation : Valuation (MvPolynomial (Fin N) ℤ) ℝ≥0 where
  toFun := w
  map_zero' := hw.1
  map_one' := hw.2.1
  map_mul' := hw.2.2.1
  map_add_le_max' := hw.2.2.2

abbrev SuppQuot := MvPolynomial (Fin N) ℤ ⧸ (toValuation w hw).supp

noncomputable def valuationSuppQuot : Valuation (SuppQuot w hw) ℝ≥0 := (toValuation w hw).onQuot le_rfl

instance instIsDomainSuppQuot : IsDomain (SuppQuot w hw) := Ideal.Quotient.isDomain _

theorem nonZeroDivisors_le_supp_primeCompl : nonZeroDivisors (SuppQuot w hw) ≤ (valuationSuppQuot w hw).supp.primeCompl := by
  intro x hx hsupp
  have h0 := Valuation.supp_quot_supp (toValuation w hw)
  change x ∈ ((toValuation w hw).onQuot le_rfl).supp at hsupp
  rw [h0, Ideal.zero_eq_bot, Ideal.mem_bot] at hsupp
  exact nonZeroDivisors.ne_zero hx hsupp

abbrev FracSuppQuot := FractionRing (SuppQuot w hw)

noncomputable def valuationFrac : Valuation (FracSuppQuot w hw) ℝ≥0 :=
  (valuationSuppQuot w hw).extendToLocalization (nonZeroDivisors_le_supp_primeCompl w hw) (FracSuppQuot w hw)

noncomputable def absoluteValue : AbsoluteValue (FracSuppQuot w hw) ℝ where
  toFun x := (valuationFrac w hw x : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := (valuationFrac w hw x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h := ((valuationFrac w hw).map_add x y).trans (max_le_add_of_nonneg (by positivity) (by positivity))
    have h' := NNReal.coe_le_coe.2 h
    rwa [NNReal.coe_add] at h'

noncomputable instance instNormedFieldFracSuppQuot : NormedField (FracSuppQuot w hw) := (absoluteValue w hw).toNormedField

theorem norm_eq_valuationFrac (x : FracSuppQuot w hw) : ‖x‖ = (valuationFrac w hw x : ℝ) := rfl

noncomputable def mapFracSuppQuot : MvPolynomial (Fin N) ℤ →+* FracSuppQuot w hw :=
  (algebraMap (SuppQuot w hw) (FracSuppQuot w hw)).comp (Ideal.Quotient.mk (toValuation w hw).supp)

theorem norm_mapFracSuppQuot (g : MvPolynomial (Fin N) ℤ) : ‖mapFracSuppQuot w hw g‖ = w g := by
  show ((valuationFrac w hw) (algebraMap (SuppQuot w hw) (FracSuppQuot w hw) (Ideal.Quotient.mk (toValuation w hw).supp g)) : ℝ) = w g
  rw [valuationFrac, Valuation.extendToLocalization_apply_map_apply]
  rfl

instance instIsUltrametricDistFracSuppQuot : IsUltrametricDist (FracSuppQuot w hw) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [norm_eq_valuationFrac]
    exact_mod_cast (valuationFrac w hw).map_add x y

abbrev CompletedFrac := UniformSpace.Completion (FracSuppQuot w hw)

instance instIsUltrametricDistCompletedFrac : IsUltrametricDist (CompletedFrac w hw) := IsUltrametricDist.of_normedAlgebra (FracSuppQuot w hw)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CompletedAlgebraicClosure
