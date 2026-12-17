import Desingularization.SemistableReduction.LevelSubgroups.OrthonormalRowCombination
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma coeff_restrictFiber (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff I (restrictToFrameVariables (j := j) f) = coeff (Finsupp.mapDomain Subtype.val I) f := rfl

lemma restrictFiber_mul_of_varsSubset {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    restrictToFrameVariables (j := j) (F * G) = constantCoeff F • restrictToFrameVariables (j := j) G := by
  classical
  ext I
  rw [coeff_restrictFiber, coeff_smul, coeff_restrictFiber, coeff_mul]
  rw [Finset.sum_eq_single (0, Finsupp.mapDomain Subtype.val I)]
  · simp
  · rintro ⟨q1, q2⟩ hq hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h1 : coeff q1 F = 0
    · simp [h1]
    exfalso
    have hq1 : q1 = 0 := by
      ext m
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hm
      have hmS := hF q1 h1 m (Finsupp.mem_support_iff.2 hm)
      have hle : q1 m ≤ (Finsupp.mapDomain Subtype.val I) m := by
        rw [← hq]; simp
      have hmem : m ∈ (Finsupp.mapDomain Subtype.val I).support :=
        Finsupp.mem_support_iff.2 (by omega)
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem)
      exact absurd x.2 (by simp at hmS; omega)
    subst hq1
    simp at hq
    exact hne (by rw [hq])
  · intro h; exfalso; exact h (by simp)
end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestr_smul (c : P) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (c • f) := by
  intro ε hε
  by_cases hc : c = 0
  · refine Set.Finite.subset (Set.finite_empty) fun I hI => ?_
    simp [hc] at hI; linarith
  · have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
    refine (hf (ε / ‖c‖) (by positivity)).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq, coeff_smul, norm_mul] at hI ⊢
    rw [div_le_iff₀ hc']; linarith

lemma isRestr_add {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) := by
  intro ε hε
  refine ((hf ε hε).union (hg ε hε)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_add] at hI
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
  have := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
  have : max ‖coeff I f‖ ‖coeff I g‖ < ε := max_lt h.1 h.2
  linarith

lemma isRestr_sum_smul {ι : Type*} (s : Finset ι) (c : ι → P) (f : ι → MvPowerSeries σ P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, c i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine Set.Finite.subset Set.finite_empty fun I hI => ?_
    simp at hI; linarith
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRestr_add (isRestr_smul _ (hf a)) ih

lemma evalAt_sum_smul [CompleteSpace P] {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) {ι : Type*}
    (s : Finset ι) (c : ι → P) (f : ι → MvPowerSeries σ P) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_add_of_isRestricted ha (isRestr_smul _ (hf b)) (isRestr_sum_smul s c f hf),
      Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_smul_eq_mul ha, ih]

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (x : ι → P) (hx : ∀ i, ‖x i‖ < 1) :
    ‖∑ i ∈ s, x i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hx a) ih)
end

end Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
