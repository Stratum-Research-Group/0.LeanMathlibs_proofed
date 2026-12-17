import Desingularization.SemistableReduction.InitialFrames.OrthonormalFlagExpansion
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

section
variable {k P Q : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] {m : ℕ} (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

lemma supNorm_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  congr 1
  ext I
  rw [coeff_map, hi]

lemma isBounded_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun I => ?_⟩
  rw [coeff_map, hi]
  exact hC I

lemma isRestricted_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (map i f) := fun ε hε =>
  (hf ε hε).subset fun I hI => by simpa [coeff_map, hi] using hI

lemma coeffsNormLeOne_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : CoeffsNormLeOne f) : CoeffsNormLeOne (map i f) := fun I => by
  rw [coeff_map, hi]
  exact hf I

lemma map_subst [CompleteSpace P] {σ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hσ : ∀ l, CoeffsNormLeOne (σ l)) {D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hD : Desingularization.NonarchimedeanAnalysis.IsRestricted D) : map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ D) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map i (σ l)) (map i D) := by
  ext J
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  rw [(summable_coeff_mul_coeff_monomialSeries hσ hD J).map_tsum i hc]
  congr 1
  ext I
  rw [map_mul, coeff_map]
  congr 1
  rw [← coeff_map]
  congr 1
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : HullSetting p η n n' j m}

lemma monomial_mem_ambientField (w : Fin m → T.KK) (I : Fin m →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => (w l : P)) I ∈ T.KK := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  exact T.KK.prod_mem fun l _ => T.KK.pow_mem (w l).2 _

lemma evalAt_mem_ambientField [CompleteSpace P] (w : Fin m → T.KK) (hw : ∀ l, ‖(w l : P)‖ ≤ 1)
    {D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hD : Desingularization.NonarchimedeanAnalysis.IsRestricted D) (hDK : ∀ I, coeff I D ∈ T.K') :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (w l : P)) D ∈ T.KK := by
  have hs := summable_coeff_mul_monomial (b := fun l => (w l : P)) hw hD
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine T.closed.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun S => ?_)
  exact T.KK.sum_mem fun I _ => T.KK.mul_mem (T.le₂ (hDK I)) (monomial_mem_ambientField w I)

end
end Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation
