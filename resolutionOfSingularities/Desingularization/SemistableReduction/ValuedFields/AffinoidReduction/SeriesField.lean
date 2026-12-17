import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesFields
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable (σ : Type) [Fintype σ] (N : Type u) [NormedField N] [IsUltrametricDist N]

noncomputable abbrev BoundedIntegers : Subring (MvPowerSeries σ N) := (bounded σ N).toSubring

variable {σ N}

lemma mem_integers_iff {f : MvPowerSeries σ N} : f ∈ BoundedIntegers σ N ↔ IsBounded f := Iff.rfl

lemma norm_mul_le {f g : MvPowerSeries σ N} (hf : IsBounded f) (hg : IsBounded g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f * g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := by
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact supNorm_mul hf hg

lemma hasBoundedCoeffs_coe (f : BoundedIntegers σ N) : IsBounded (f : MvPowerSeries σ N) := f.2

noncomputable def seriesNorm (f : BoundedIntegers σ N) : ℝ≥0 := ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ N), supNorm_nonneg _⟩

lemma coe_norm_apply (f : BoundedIntegers σ N) : (seriesNorm f : ℝ) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ N) := rfl

variable (σ N)

noncomputable def integerValuation : Valuation (BoundedIntegers σ N) ℝ≥0 where
  toFun f := seriesNorm f
  map_zero' := by apply NNReal.eq; rw [coe_norm_apply]; simp [supNorm_zero]
  map_one' := by apply NNReal.eq; rw [coe_norm_apply]; simp [supNorm_one]
  map_mul' f g := by
    apply NNReal.eq; rw [NNReal.coe_mul, coe_norm_apply, coe_norm_apply, coe_norm_apply]
    exact norm_mul_le (hasBoundedCoeffs_coe f) (hasBoundedCoeffs_coe g)
  map_add_le_max' f g := by
    have h := supNorm_add_le (hasBoundedCoeffs_coe f) (hasBoundedCoeffs_coe g)
    show seriesNorm (f + g) ≤ max (seriesNorm f) (seriesNorm g)
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_norm_apply, coe_norm_apply, coe_norm_apply]
    simpa using h

variable {σ N}

lemma valuation_apply (f : BoundedIntegers σ N) : (integerValuation σ N f : ℝ) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ N) := rfl

lemma hasSum_series : nonZeroDivisors (BoundedIntegers σ N) ≤ (integerValuation σ N).supp.primeCompl := by
  intro f hf hmem'
  have hmem : integerValuation σ N f = 0 := (Valuation.mem_supp_iff _ _).1 hmem'
  have h0 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ N) = 0 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hmem
    simpa [valuation_apply] using this
  have : (f : MvPowerSeries σ N) = 0 := eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_coe f) h0
  exact nonZeroDivisors.ne_zero hf (Subtype.ext this)

variable (σ N)

abbrev IntegerRing := FractionRing (BoundedIntegers σ N)

noncomputable def fieldValuation : Valuation (IntegerRing σ N) ℝ≥0 := (integerValuation σ N).extendToLocalization hasSum_series (IntegerRing σ N)

noncomputable def absValue : AbsoluteValue (IntegerRing σ N) ℝ where
  toFun x := (fieldValuation σ N x : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := (fieldValuation σ N x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h := (fieldValuation σ N).map_add x y
    have h' : (fieldValuation σ N (x + y) : ℝ) ≤ max (fieldValuation σ N x : ℝ) (fieldValuation σ N y) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (fieldValuation σ N x).2 (fieldValuation σ N y).2)

abbrev SeriesField := UniformSpace.Completion (WithAbs (absValue σ N))

variable {σ N}

lemma abs_add_le_max (x y : IntegerRing σ N) : absValue σ N (x + y) ≤ max (absValue σ N x) (absValue σ N y) := by
  have h := (fieldValuation σ N).map_add x y
  show (fieldValuation σ N (x + y) : ℝ) ≤ max (fieldValuation σ N x : ℝ) (fieldValuation σ N y)
  exact_mod_cast h

lemma abs_algebraMap (f : BoundedIntegers σ N) : absValue σ N (algebraMap (BoundedIntegers σ N) (IntegerRing σ N) f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ N) := by
  show (fieldValuation σ N _ : ℝ) = _
  rw [fieldValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

instance instIsUltrametricDistSeriesField : IsUltrametricDist (SeriesField σ N) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_le (continuous_norm.comp continuous_add)
      ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
  · intro a b
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs,
      WithAbs.ofAbs_add]
    exact abs_add_le_max _ _

variable (σ N)

noncomputable def zetaInField : IntegerRing σ N →+* SeriesField σ N :=
  (UniformSpace.Completion.coeRingHom).comp
    ((WithAbs.equiv (absValue σ N)).symm : IntegerRing σ N ≃+* WithAbs (absValue σ N)).toRingHom

noncomputable def zeta : BoundedIntegers σ N →+* SeriesField σ N := (zetaInField σ N).comp (algebraMap (BoundedIntegers σ N) (IntegerRing σ N))

variable {σ N}

lemma norm_embedding (f : BoundedIntegers σ N) : ‖zeta σ N f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries σ N) := by
  show ‖((WithAbs.toAbs (absValue σ N) (algebraMap (BoundedIntegers σ N) (IntegerRing σ N) f) : WithAbs _) : SeriesField σ N)‖ = _
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq, abs_algebraMap]

lemma denseRange_embedding (x : SeriesField σ N) (e : ℝ) (he : 0 < e) :
    ∃ f g : BoundedIntegers σ N, ‖x - zeta σ N f / zeta σ N g‖ < e := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe
    (α := WithAbs (absValue σ N))) x e he
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := BoundedIntegers σ N) (WithAbs.ofAbs y)
  refine ⟨a, b, ?_⟩
  have key : zeta σ N a / zeta σ N b = (y : SeriesField σ N) := by
    have h1 : zeta σ N a / zeta σ N b =
        zetaInField σ N (algebraMap (BoundedIntegers σ N) (IntegerRing σ N) a / algebraMap (BoundedIntegers σ N) (IntegerRing σ N) b) := by
      rw [map_div₀]; rfl
    rw [h1, hab]; rfl
  rw [key, ← dist_eq_norm]
  exact hy
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesFields
