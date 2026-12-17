import Desingularization.SemistableReduction.LevelSubgroups.IsometryFromTaylorAtPoint
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma coeff_fiberAt_zero (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff I (restrictFiberAt hj 0 F) = coeff (Finsupp.mapDomain Subtype.val I) F := by
  show Desingularization.NonarchimedeanAnalysis.evalTsum 0 (frameCoeff hj F I) = _
  rw [evalAt_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_fiberCoeff_eq_coeff_add, Finsupp.mapDomain_zero, zero_add]

lemma fiberAt_zero_sum (hj : j ≤ n) {ι : Type*} (s : Finset ι) (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    restrictFiberAt hj 0 (∑ i ∈ s, F i) = ∑ i ∈ s, restrictFiberAt hj 0 (F i) := by
  ext I; rw [map_sum, coeff_fiberAt_zero, map_sum]; simp only [coeff_fiberAt_zero]

lemma coeff_mul_of_onlyIn {F G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff (Finsupp.mapDomain Subtype.val I) (F * G) =
      constantCoeff F * coeff (Finsupp.mapDomain Subtype.val I) G := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, Finsupp.mapDomain Subtype.val I)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨A, B⟩ hAB hne
    have hAB : A + B = Finsupp.mapDomain Subtype.val I := Finset.HasAntidiagonal.mem_antidiagonal.1 hAB
    by_cases hA : A = 0
    · exfalso; apply hne; subst hA; simp only [zero_add] at hAB; rw [hAB]
    · obtain ⟨m, hm⟩ : ∃ m, m ∈ A.support := by
        by_contra h; push Not at h; exact hA (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
      by_cases hc : coeff A F = 0
      · simp [hc]
      · exfalso
        have hlt : (m : ℕ) < j := hF A hc m hm
        have hm' : m ∈ (Finsupp.mapDomain Subtype.val I).support := by
          rw [Finsupp.mem_support_iff] at hm ⊢
          rw [← hAB]; simp only [Finsupp.coe_add, Pi.add_apply]; omega
        have := Finsupp.mapDomain_support hm'
        simp only [Finset.mem_image] at this
        obtain ⟨i, _, rfl⟩ := this
        exact absurd i.2 (by omega)
  · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add _))
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top)

noncomputable def fiberAtZero (z : Y.KKj) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P := restrictFiberAt hj 0 (Y.tayj z)

lemma coeff_fiberAtZero (z : Y.KKj) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : coeff I (fiberAtZero Y z) = coeff (Finsupp.mapDomain Subtype.val I) (Y.tayj z) :=
  coeff_fiberAt_zero hj _ I

lemma fiberAtZero_sum {ι : Type*} (s : Finset ι) (z : ι → Y.KKj) : fiberAtZero Y (∑ i ∈ s, z i) = ∑ i ∈ s, fiberAtZero Y (z i) := by
  rw [fiberAtZero, map_sum, fiberAt_zero_sum]; rfl

lemma fiberAtZero_mul_of_mem_levelField (hT : TaylorProperties Y) (κ z : Y.KKj) (hκ : (κ : P) ∈ Y.Kj) : fiberAtZero Y (κ * z) = (κ : P) • fiberAtZero Y z := by
  ext I
  rw [coeff_fiberAtZero, map_mul, coeff_mul_of_onlyIn (hT.only κ hκ), Y.tayj_c, MvPowerSeries.coeff_smul, coeff_fiberAtZero]

lemma norm_coeff_fiberAtZero_le (z : Y.KKj) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : ‖coeff I (fiberAtZero Y z)‖ ≤ ‖(z : P)‖ := by
  rw [coeff_fiberAtZero]; exact Y.tayj_le z _

lemma fiberAtZero_embedding (hT : TaylorProperties Y) (h : Y.S.M) : fiberAtZero Y ⟨η h, hT.memK h⟩ = restrictFiberAt hj 0 (Y.S.Φ h) := by
  rw [fiberAtZero, hT.taylor_eq_embedding h _ rfl]
end
end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
