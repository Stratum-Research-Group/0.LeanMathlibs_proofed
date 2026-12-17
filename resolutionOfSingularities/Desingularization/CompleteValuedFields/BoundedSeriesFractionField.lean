import Desingularization.CompleteValuedFields.PolydiscSeriesIntersection
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]

instance instNoZeroDivisorsBoundedSeries : NoZeroDivisors (boundedSeries (Fin j) P) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    have := congrArg (fun x : boundedSeries (Fin j) P => supNorm (x : Polydisc.PolydiscSeries j P)) h
    simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, supNorm_zero] at this
    rw [supNorm_mul f.2 g.2] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (Subtype.ext (eq_zero_of_supNorm_eq_zero f.2 h1))
    · exact Or.inr (Subtype.ext (eq_zero_of_supNorm_eq_zero g.2 h1))

instance instIsDomainBoundedSeries : IsDomain (boundedSeries (Fin j) P) := NoZeroDivisors.to_isDomain _

noncomputable def supNormNonneg (f : boundedSeries (Fin j) P) : ℝ≥0 := ⟨supNorm (f : Polydisc.PolydiscSeries j P), supNorm_nonneg _⟩

lemma coe_supNormNonneg (f : boundedSeries (Fin j) P) : (supNormNonneg j P f : ℝ) = supNorm (f : Polydisc.PolydiscSeries j P) := rfl

noncomputable def supNormValuation : Valuation (boundedSeries (Fin j) P) ℝ≥0 where
  toFun := supNormNonneg j P
  map_zero' := NNReal.eq (by rw [coe_supNormNonneg]; simp [supNorm_zero])
  map_one' := NNReal.eq (by rw [coe_supNormNonneg]; simp [supNorm_one])
  map_mul' f g := NNReal.eq (by
    rw [NNReal.coe_mul, coe_supNormNonneg, coe_supNormNonneg, coe_supNormNonneg, Subalgebra.coe_mul]; exact supNorm_mul f.2 g.2)
  map_add_le_max' f g := by
    show supNormNonneg j P (f + g) ≤ max (supNormNonneg j P f) (supNormNonneg j P g)
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_supNormNonneg, coe_supNormNonneg, coe_supNormNonneg]
    exact supNorm_add_le f.2 g.2

lemma supNormValuation_apply (f : boundedSeries (Fin j) P) : (supNormValuation j P f : ℝ) = supNorm (f : Polydisc.PolydiscSeries j P) := rfl

lemma nonZeroDivisors_le_supNormValuation_supp_primeCompl : nonZeroDivisors (boundedSeries (Fin j) P) ≤ (supNormValuation j P).supp.primeCompl := by
  intro f hf
  rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
  intro h0
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  apply hf0
  apply Subtype.ext
  apply eq_zero_of_supNorm_eq_zero f.2
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
  simpa [supNormValuation_apply] using this

abbrev BoundedSeriesFractionField := FractionRing (boundedSeries (Fin j) P)

noncomputable def fractionFieldValuation : Valuation (BoundedSeriesFractionField j P) ℝ≥0 :=
  (supNormValuation j P).extendToLocalization (nonZeroDivisors_le_supNormValuation_supp_primeCompl j P) (BoundedSeriesFractionField j P)

lemma fractionFieldValuation_algebraMap (f : boundedSeries (Fin j) P) :
    fractionFieldValuation j P (algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P) f) = supNormValuation j P f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

noncomputable def fractionFieldAbs : AbsoluteValue (BoundedSeriesFractionField j P) ℝ where
  toFun x := (fractionFieldValuation j P x : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have := (fractionFieldValuation j P).map_add x y
    rw [← NNReal.coe_le_coe, NNReal.coe_max] at this
    exact this.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

noncomputable instance instNormedFieldBoundedSeriesFractionField : NormedField (BoundedSeriesFractionField j P) := (fractionFieldAbs j P).toNormedField

lemma norm_eq_fractionFieldValuation (x : BoundedSeriesFractionField j P) : ‖x‖ = (fractionFieldValuation j P x : ℝ) := rfl

instance instIsUltrametricDistBoundedSeriesFractionField : IsUltrametricDist (BoundedSeriesFractionField j P) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    rw [norm_eq_fractionFieldValuation, norm_eq_fractionFieldValuation, norm_eq_fractionFieldValuation, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact (fractionFieldValuation j P).map_add x y

abbrev CompletedBoundedSeriesField := UniformSpace.Completion (BoundedSeriesFractionField j P)

instance instIsUltrametricDistCompletedBoundedSeriesField : IsUltrametricDist (CompletedBoundedSeriesField j P) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact IsUltrametricDist.norm_add_le_max a b

noncomputable def boundedSeriesToCompletion : boundedSeries (Fin j) P →+* CompletedBoundedSeriesField j P :=
  (UniformSpace.Completion.coeRingHom).comp (algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P))

lemma boundedSeriesToCompletion_apply (f : boundedSeries (Fin j) P) :
    boundedSeriesToCompletion j P f = ((algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P) f : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P) := rfl

lemma norm_boundedSeriesToCompletion (f : boundedSeries (Fin j) P) : ‖boundedSeriesToCompletion j P f‖ = supNorm (f : Polydisc.PolydiscSeries j P) := by
  rw [boundedSeriesToCompletion_apply, UniformSpace.Completion.norm_coe, norm_eq_fractionFieldValuation, fractionFieldValuation_algebraMap, supNormValuation_apply]

lemma exists_norm_sub_div_boundedSeriesToCompletion_lt (x : CompletedBoundedSeriesField j P) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : boundedSeries (Fin j) P, ‖x - boundedSeriesToCompletion j P a / boundedSeriesToCompletion j P b‖ < ε := by
  obtain ⟨y, hy⟩ := (Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe
    (α := BoundedSeriesFractionField j P))) x ε hε
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := boundedSeries (Fin j) P) y
  refine ⟨a, b, ?_⟩
  have e : ((algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P) a / algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P) b :
      BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P) = boundedSeriesToCompletion j P a / boundedSeriesToCompletion j P b :=
    map_div₀ (UniformSpace.Completion.coeRingHom (α := BoundedSeriesFractionField j P)) _ _
  rw [← e, ← dist_eq_norm]
  exact hy

end

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
