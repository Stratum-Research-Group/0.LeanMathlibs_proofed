import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (σ : Type) [Fintype σ] (N : Type u) [NormedField N] [IsUltrametricDist N]

noncomputable abbrev boundedSubring : Subring (MvPowerSeries σ N) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ N).toSubring

variable {σ N}

lemma mem_boundedSubring {f : MvPowerSeries σ N} : f ∈ boundedSubring σ N ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := Iff.rfl

lemma supNorm_mul {f g : MvPowerSeries σ N} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f * g) = Desingularization.NonarchimedeanAnalysis.supNorm f * Desingularization.NonarchimedeanAnalysis.supNorm g := by
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hf hg

lemma hasBoundedCoeffs_coe (f : boundedSubring σ N) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries σ N) := f.2

noncomputable def supNorm (f : boundedSubring σ N) : ℝ≥0 := ⟨Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _⟩

lemma coe_supNorm (f : boundedSubring σ N) : (supNorm f : ℝ) = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) := rfl

variable (σ N)

noncomputable def supValuation : Valuation (boundedSubring σ N) ℝ≥0 where
  toFun f := supNorm f
  map_zero' := by apply NNReal.eq; rw [coe_supNorm]; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]
  map_one' := by apply NNReal.eq; rw [coe_supNorm]; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
  map_mul' f g := by
    apply NNReal.eq; rw [NNReal.coe_mul, coe_supNorm, coe_supNorm, coe_supNorm]
    exact supNorm_mul (hasBoundedCoeffs_coe f) (hasBoundedCoeffs_coe g)
  map_add_le_max' f g := by
    have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_coe f) (hasBoundedCoeffs_coe g)
    show supNorm (f + g) ≤ max (supNorm f) (supNorm g)
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_supNorm, coe_supNorm, coe_supNorm]
    simpa using h

variable {σ N}

lemma supValuation_apply (f : boundedSubring σ N) : (supValuation σ N f : ℝ) = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) := rfl

lemma nonZeroDivisors_le_primeCompl_supp_supValuation : nonZeroDivisors (boundedSubring σ N) ≤ (supValuation σ N).supp.primeCompl := by
  intro f hf hmem'
  have hmem : supValuation σ N f = 0 := (Valuation.mem_supp_iff _ _).1 hmem'
  have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) = 0 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hmem; simpa [supValuation_apply] using this
  have : (f : MvPowerSeries σ N) = 0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_coe f) h0
  exact nonZeroDivisors.ne_zero hf (Subtype.ext this)

variable (σ N)

abbrev fractionField := FractionRing (boundedSubring σ N)

noncomputable def fractionFieldValuation : Valuation (fractionField σ N) ℝ≥0 := (supValuation σ N).extendToLocalization nonZeroDivisors_le_primeCompl_supp_supValuation (fractionField σ N)

noncomputable def supAbsoluteValue : AbsoluteValue (fractionField σ N) ℝ where
  toFun x := (fractionFieldValuation σ N x : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := (fractionFieldValuation σ N x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h := (fractionFieldValuation σ N).map_add x y
    have h' : (fractionFieldValuation σ N (x + y) : ℝ) ≤ max (fractionFieldValuation σ N x : ℝ) (fractionFieldValuation σ N y) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (fractionFieldValuation σ N x).2 (fractionFieldValuation σ N y).2)

abbrev completion := UniformSpace.Completion (WithAbs (supAbsoluteValue σ N))

variable {σ N}

lemma supAbsoluteValue_add_le_max (x y : fractionField σ N) : supAbsoluteValue σ N (x + y) ≤ max (supAbsoluteValue σ N x) (supAbsoluteValue σ N y) := by
  have h := (fractionFieldValuation σ N).map_add x y
  show (fractionFieldValuation σ N (x + y) : ℝ) ≤ max (fractionFieldValuation σ N x : ℝ) (fractionFieldValuation σ N y)
  exact_mod_cast h

lemma supAbsoluteValue_algebraMap (f : boundedSubring σ N) : supAbsoluteValue σ N (algebraMap (boundedSubring σ N) (fractionField σ N) f) = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) := by
  show (fractionFieldValuation σ N _ : ℝ) = _
  rw [fractionFieldValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

instance instIsUltrametricDistCompletion : IsUltrametricDist (completion σ N) := by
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
    exact supAbsoluteValue_add_le_max _ _

variable (σ N)

noncomputable def fractionFieldToCompletion : fractionField σ N →+* completion σ N :=
  (UniformSpace.Completion.coeRingHom).comp
    ((WithAbs.equiv (supAbsoluteValue σ N)).symm : fractionField σ N ≃+* WithAbs (supAbsoluteValue σ N)).toRingHom

noncomputable def toCompletion : boundedSubring σ N →+* completion σ N := (fractionFieldToCompletion σ N).comp (algebraMap (boundedSubring σ N) (fractionField σ N))

variable {σ N}

lemma norm_toCompletion (f : boundedSubring σ N) : ‖toCompletion σ N f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) := by
  show ‖((WithAbs.toAbs (supAbsoluteValue σ N) (algebraMap (boundedSubring σ N) (fractionField σ N) f) : WithAbs _) : completion σ N)‖ = _
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq, supAbsoluteValue_algebraMap]

lemma exists_norm_sub_toCompletion_div_lt (x : completion σ N) (e : ℝ) (he : 0 < e) :
    ∃ f g : boundedSubring σ N, ‖x - toCompletion σ N f / toCompletion σ N g‖ < e := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe
    (α := WithAbs (supAbsoluteValue σ N))) x e he
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := boundedSubring σ N) (WithAbs.ofAbs y)
  refine ⟨a, b, ?_⟩
  have : toCompletion σ N a / toCompletion σ N b = (y : completion σ N) := by
    have h1 : toCompletion σ N a / toCompletion σ N b =
        fractionFieldToCompletion σ N (algebraMap (boundedSubring σ N) (fractionField σ N) a / algebraMap (boundedSubring σ N) (fractionField σ N) b) := by
      rw [map_div₀]; rfl
    rw [h1, hab]; rfl
  rw [this, ← dist_eq_norm]; exact hy
end
end Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
