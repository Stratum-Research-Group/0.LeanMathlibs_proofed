import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LinearCombinationApproximation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

section
variable {k P Q : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] {m : ℕ} (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

lemma supNorm_map (f : GlobalFrames.series m P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (map i f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm; congr 1; ext I; rw [coeff_map, hi]

lemma hasBoundedCoeffs_map {f : GlobalFrames.series m P} (hf : IsBounded f) : IsBounded (map i f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_map, hi]; exact hC I⟩

lemma isRestricted_map {f : GlobalFrames.series m P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (map i f) := fun ε hε =>
  (hf ε hε).subset fun I hI => by simpa [coeff_map, hi] using hI

lemma isIntegral_map {f : GlobalFrames.series m P} (hf : IntegralityCondition f) : IntegralityCondition (map i f) := fun I => by
  rw [coeff_map, hi]; exact hf I

lemma map_comp [CompleteSpace P] {σ : Fin m → GlobalFrames.series m P} (hσ : ∀ l, IntegralityCondition (σ l)) {D : GlobalFrames.series m P}
    (hD : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted D) : map i (GlobalFrames.comparison σ D) = GlobalFrames.comparison (fun l => map i (σ l)) (map i D) := by
  ext J
  rw [coeff_map, coeff_comp, coeff_comp]
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  rw [(Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.summable_comp hσ hD J).map_tsum i hc]
  congr 1; ext I
  rw [map_mul, coeff_map]
  congr 1
  rw [← coeff_map]
  congr 1
  simp only [monomialSet, Finsupp.prod, map_prod, map_pow]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : LiftedReductionData p η n n' j m}

lemma monomial_mem (w : Fin m → T.KK) (I : Fin m →₀ ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => (w l : P)) I ∈ T.KK := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
  exact T.KK.prod_mem fun l _ => T.KK.pow_mem (w l).2 _

lemma evalAt_mem [CompleteSpace P] (w : Fin m → T.KK) (hw : ∀ l, ‖(w l : P)‖ ≤ 1)
    {D : GlobalFrames.series m P} (hD : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted D) (hDK : ∀ I, coeff I D ∈ T.K') :
    evalAt (fun l => (w l : P)) D ∈ T.KK := by
  have hs := Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.summable_eval (b := fun l => (w l : P)) hw hD
  rw [eval_eq_tsum]
  refine T.closed.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun S => ?_)
  exact T.KK.sum_mem fun I _ => T.KK.mul_mem (T.le₂ (hDK I)) (monomial_mem w I)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField
