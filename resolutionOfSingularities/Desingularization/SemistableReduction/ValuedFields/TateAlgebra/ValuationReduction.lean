import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TranscendenceDegreeBound
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable (σ : Type) (Q : Type u) [NormedField Q] [IsUltrametricDist Q]

def ringOfIntegers : Subring (MvPowerSeries σ Q) where
  carrier := {f | integralElements f}
  mul_mem' := integralSubring_mul
  one_mem' := integralSubring_one
  add_mem' := integralSubring_add
  zero_mem' := fun I => by simp
  neg_mem' := fun hf I => by rw [map_neg, norm_neg]; exact hf I

variable {σ Q}

lemma integerRing_isBounded (f : ringOfIntegers σ Q) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (f : MvPowerSeries σ Q) := ⟨1, f.2⟩

lemma sup_norm_integerRing_le (f : ringOfIntegers σ Q) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ Q) ≤ 1 :=
  supNorm_le zero_le_one f.2

variable (σ Q)

def smallValuationIdeal : Ideal (ringOfIntegers σ Q) where
  carrier := {f | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ Q) < 1}
  add_mem' {f g} hf hg := lt_of_le_of_lt (supNorm_add_le (integerRing_isBounded f) (integerRing_isBounded g))
    (max_lt hf hg)
  zero_mem' := by show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (0 : MvPowerSeries σ Q) < 1; rw [supNorm_zero]; exact zero_lt_one
  smul_mem' c f hf := by
    show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((c * f : ringOfIntegers σ Q) : MvPowerSeries σ Q) < 1
    rw [Subring.coe_mul]
    refine lt_of_le_of_lt (supNorm_mul_le (integerRing_isBounded c) (integerRing_isBounded f)) ?_
    calc Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c : MvPowerSeries σ Q) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ Q)
        ≤ 1 * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ Q) :=
          mul_le_mul_of_nonneg_right (sup_norm_integerRing_le c) (supNorm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hf

lemma mem_ideal_of_norm_lt_one (f : ringOfIntegers σ Q) : f ∈ smallValuationIdeal σ Q ↔ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ Q) < 1 := Iff.rfl

variable [LinearOrder σ] [Finite σ]

instance instIsPrimeSmallValuationIdeal : (smallValuationIdeal σ Q).IsPrime where
  ne_top' := by
    intro h
    have : (1 : ringOfIntegers σ Q) ∈ smallValuationIdeal σ Q := by rw [h]; trivial
    rw [mem_ideal_of_norm_lt_one] at this
    have h1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((1 : ringOfIntegers σ Q) : MvPowerSeries σ Q) = 1 := supNorm_one
    linarith
  mem_or_mem' {f g} hfg := by
    rw [mem_ideal_of_norm_lt_one, mem_ideal_of_norm_lt_one]
    have e : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((f * g : ringOfIntegers σ Q) : MvPowerSeries σ Q) =
        Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ Q) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g : MvPowerSeries σ Q) :=
      supNorm_mul (integerRing_isBounded f) (integerRing_isBounded g)
    have hfg' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((f * g : ringOfIntegers σ Q) : MvPowerSeries σ Q) < 1 := hfg
    rw [e] at hfg'
    by_contra h
    push Not at h
    nlinarith [supNorm_nonneg (f : MvPowerSeries σ Q), supNorm_nonneg (g : MvPowerSeries σ Q)]

abbrev valuationRing := FractionRing (ringOfIntegers σ Q ⧸ smallValuationIdeal σ Q)

noncomputable def reduction : ringOfIntegers σ Q →+* valuationRing σ Q :=
  (algebraMap (ringOfIntegers σ Q ⧸ smallValuationIdeal σ Q) (valuationRing σ Q)).comp (Ideal.Quotient.mk _)

variable {σ Q}

lemma reduction_eq_zero_iff (f : ringOfIntegers σ Q) : reduction σ Q f = 0 ↔ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ Q) < 1 := by
  rw [reduction, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem,
    mem_ideal_of_norm_lt_one]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
