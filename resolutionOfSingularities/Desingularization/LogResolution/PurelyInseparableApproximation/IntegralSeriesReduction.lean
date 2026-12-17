import Desingularization.LogResolution.PurelyInseparableApproximation.RestrictedSeriesExpansion
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable (σ : Type) (Q : Type u) [NormedField Q] [IsUltrametricDist Q]

def integralSeriesSubring : Subring (MvPowerSeries σ Q) where
  carrier := {f | IsIntegralSeries f}
  mul_mem' := isIntegralSeries_mul
  one_mem' := isIntegralSeries_one
  add_mem' := isIntegralSeries_add
  zero_mem' := fun I => by simp
  neg_mem' := fun hf I => by rw [map_neg, norm_neg]; exact hf I

variable {σ Q}

lemma hasBoundedCoeffs_integralSeriesSubring (f : integralSeriesSubring σ Q) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries σ Q) := ⟨1, f.2⟩

lemma supNorm_integralSeriesSubring_le_one (f : integralSeriesSubring σ Q) : Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) ≤ 1 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one f.2

variable (σ Q)

def supNormLtOneIdeal : Ideal (integralSeriesSubring σ Q) where
  carrier := {f | supNorm (f : MvPowerSeries σ Q) < 1}
  add_mem' {f g} hf hg := lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_integralSeriesSubring f) (hasBoundedCoeffs_integralSeriesSubring g))
    (max_lt hf hg)
  zero_mem' := by show Desingularization.NonarchimedeanAnalysis.supNorm (0 : MvPowerSeries σ Q) < 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_lt_one
  smul_mem' c f hf := by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((c * f : integralSeriesSubring σ Q) : MvPowerSeries σ Q) < 1
    rw [Subring.coe_mul]
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_integralSeriesSubring c) (hasBoundedCoeffs_integralSeriesSubring f)) ?_
    calc Desingularization.NonarchimedeanAnalysis.supNorm (c : MvPowerSeries σ Q) * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q)
        ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) :=
          mul_le_mul_of_nonneg_right (supNorm_integralSeriesSubring_le_one c) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hf

lemma mem_supNormLtOneIdeal (f : integralSeriesSubring σ Q) : f ∈ supNormLtOneIdeal σ Q ↔ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) < 1 := Iff.rfl

variable [LinearOrder σ] [Finite σ]

instance instIsPrimeSupNormLtOneIdeal : (supNormLtOneIdeal σ Q).IsPrime where
  ne_top' := by
    intro h
    have : (1 : integralSeriesSubring σ Q) ∈ supNormLtOneIdeal σ Q := by rw [h]; trivial
    rw [mem_supNormLtOneIdeal] at this
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm ((1 : integralSeriesSubring σ Q) : MvPowerSeries σ Q) = 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one
    linarith
  mem_or_mem' {f g} hfg := by
    rw [mem_supNormLtOneIdeal, mem_supNormLtOneIdeal]
    have e : Desingularization.NonarchimedeanAnalysis.supNorm ((f * g : integralSeriesSubring σ Q) : MvPowerSeries σ Q) =
        Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) * Desingularization.NonarchimedeanAnalysis.supNorm (g : MvPowerSeries σ Q) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul (hasBoundedCoeffs_integralSeriesSubring f) (hasBoundedCoeffs_integralSeriesSubring g)
    have hfg' : Desingularization.NonarchimedeanAnalysis.supNorm ((f * g : integralSeriesSubring σ Q) : MvPowerSeries σ Q) < 1 := hfg
    rw [e] at hfg'
    by_contra h
    push Not at h
    nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (f : MvPowerSeries σ Q), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (g : MvPowerSeries σ Q)]

abbrev ResidueFractionField := FractionRing (integralSeriesSubring σ Q ⧸ supNormLtOneIdeal σ Q)

noncomputable def reduction : integralSeriesSubring σ Q →+* ResidueFractionField σ Q :=
  (algebraMap (integralSeriesSubring σ Q ⧸ supNormLtOneIdeal σ Q) (ResidueFractionField σ Q)).comp (Ideal.Quotient.mk _)

variable {σ Q}

lemma reduction_eq_zero_iff (f : integralSeriesSubring σ Q) : reduction σ Q f = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ Q) < 1 := by
  rw [reduction, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem,
    mem_supNormLtOneIdeal]

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
