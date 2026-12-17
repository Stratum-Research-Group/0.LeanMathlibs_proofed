import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NestedLinearCompactness
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]

instance instNoZeroDivisorsBounded : NoZeroDivisors (bounded (Fin j) P) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    have := congrArg (fun x : bounded (Fin j) P => supNorm (x : GlobalFrames.series j P)) h
    simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, supNorm_zero] at this
    rw [supNorm_mul f.2 g.2] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (Subtype.ext (eq_zero_of_supNorm_eq_zero f.2 h1))
    · exact Or.inr (Subtype.ext (eq_zero_of_supNorm_eq_zero g.2 h1))

instance instIsDomainBounded : IsDomain (bounded (Fin j) P) := NoZeroDivisors.to_isDomain _

noncomputable def partialSum (f : bounded (Fin j) P) : ℝ≥0 := ⟨supNorm (f : GlobalFrames.series j P), supNorm_nonneg _⟩

lemma coe_partialSum (f : bounded (Fin j) P) : (partialSum j P f : ℝ) = supNorm (f : GlobalFrames.series j P) := rfl

noncomputable def supValuation : Valuation (bounded (Fin j) P) ℝ≥0 where
  toFun := partialSum j P
  map_zero' := NNReal.eq (by rw [coe_partialSum]; simp [supNorm_zero])
  map_one' := NNReal.eq (by rw [coe_partialSum]; simp [supNorm_one])
  map_mul' f g := NNReal.eq (by
    rw [NNReal.coe_mul, coe_partialSum, coe_partialSum, coe_partialSum, Subalgebra.coe_mul]; exact supNorm_mul f.2 g.2)
  map_add_le_max' f g := by
    show partialSum j P (f + g) ≤ max (partialSum j P f) (partialSum j P g)
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_partialSum, coe_partialSum, coe_partialSum]
    exact supNorm_add_le f.2 g.2

lemma sup_apply (f : bounded (Fin j) P) : (supValuation j P f : ℝ) = supNorm (f : GlobalFrames.series j P) := rfl

lemma sup_spec : nonZeroDivisors (bounded (Fin j) P) ≤ (supValuation j P).supp.primeCompl := by
  intro f hf
  rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
  intro h0
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  apply hf0
  apply Subtype.ext
  apply eq_zero_of_supNorm_eq_zero f.2
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
  simpa [sup_apply] using this

abbrev BaseField := FractionRing (bounded (Fin j) P)

noncomputable def fieldValuation : Valuation (BaseField j P) ℝ≥0 :=
  (supValuation j P).extendToLocalization (sup_spec j P) (BaseField j P)

lemma valuation_algebraMap (f : bounded (Fin j) P) :
    fieldValuation j P (algebraMap (bounded (Fin j) P) (BaseField j P) f) = supValuation j P f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

noncomputable def absoluteValue : AbsoluteValue (BaseField j P) ℝ where
  toFun x := (fieldValuation j P x : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have := (fieldValuation j P).map_add x y
    rw [← NNReal.coe_le_coe, NNReal.coe_max] at this
    exact this.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

noncomputable instance instNormedFieldBaseField : NormedField (BaseField j P) := (absoluteValue j P).toNormedField

lemma norm_algebraMap (x : BaseField j P) : ‖x‖ = (fieldValuation j P x : ℝ) := rfl

instance instIsUltrametricDistBaseField : IsUltrametricDist (BaseField j P) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    rw [norm_algebraMap, norm_algebraMap, norm_algebraMap, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact (fieldValuation j P).map_add x y

abbrev ExtensionField := UniformSpace.Completion (BaseField j P)

instance instIsUltrametricDistExtensionField : IsUltrametricDist (ExtensionField j P) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact IsUltrametricDist.norm_add_le_max a b

noncomputable def psi : bounded (Fin j) P →+* ExtensionField j P :=
  (UniformSpace.Completion.coeRingHom).comp (algebraMap (bounded (Fin j) P) (BaseField j P))

lemma psi_apply (f : bounded (Fin j) P) :
    psi j P f = ((algebraMap (bounded (Fin j) P) (BaseField j P) f : BaseField j P) : ExtensionField j P) := rfl

lemma norm_inverseMap (f : bounded (Fin j) P) : ‖psi j P f‖ = supNorm (f : GlobalFrames.series j P) := by
  rw [psi_apply, UniformSpace.Completion.norm_coe, norm_algebraMap, valuation_algebraMap, sup_apply]

lemma denseRange_psi (x : ExtensionField j P) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : bounded (Fin j) P, ‖x - psi j P a / psi j P b‖ < ε := by
  obtain ⟨y, hy⟩ := (Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe
    (α := BaseField j P))) x ε hε
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := bounded (Fin j) P) y
  refine ⟨a, b, ?_⟩
  have e : ((algebraMap (bounded (Fin j) P) (BaseField j P) a / algebraMap (bounded (Fin j) P) (BaseField j P) b :
      BaseField j P) : ExtensionField j P) = psi j P a / psi j P b :=
    map_div₀ (UniformSpace.Completion.coeRingHom (α := BaseField j P)) _ _
  rw [← e, ← dist_eq_norm]
  exact hy

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion
