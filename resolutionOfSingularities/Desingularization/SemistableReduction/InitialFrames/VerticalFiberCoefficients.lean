import Desingularization.SemistableReduction.OrthonormalFrames.FieldTower
import Desingularization.SemistableReduction.LevelSubgroups.BaseVariableExtension
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity

section
variable {n j : ℕ}

noncomputable def verticalExponent (I : Fin n →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

lemma verticalExponent_apply (I : Fin n →₀ ℕ) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : verticalExponent I m = I m.1 := rfl

noncomputable def combinedExponent (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I

lemma combinedExponent_apply_castLE (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (m : Fin j) :
    combinedExponent hj J I (Fin.castLE hj m) = J m := by
  rw [combinedExponent, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj), Finsupp.mapDomain_of_notMem_range,
    add_zero]
  rintro ⟨v, hv⟩
  have h1 := v.2
  have h2 := m.2
  rw [hv, Fin.val_castLE] at h1
  omega

lemma combinedExponent_apply_vertical (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :
    combinedExponent hj J I v.1 = I v := by
  rw [combinedExponent, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.mapDomain_of_notMem_range,
    zero_add]
  rintro ⟨m, hm⟩
  have h1 := v.2
  have h2 := m.2
  rw [← hm, Fin.val_castLE] at h1
  omega

lemma restrictBase_combinedExponent (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : restrictBase hj (combinedExponent hj J I) = J := by
  ext m; rw [restrictBase_apply, combinedExponent_apply_castLE]

lemma verticalExponent_combinedExponent (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : verticalExponent (combinedExponent hj J I) = I := by
  ext m; rw [verticalExponent_apply, combinedExponent_apply_vertical]

lemma combinedExponent_restrictBase_verticalExponent (hj : j ≤ n) (K : Fin n →₀ ℕ) : combinedExponent hj (restrictBase hj K) (verticalExponent K) = K := by
  ext m
  by_cases h : (m : ℕ) < j
  · have : m = Fin.castLE hj ⟨m, h⟩ := Fin.ext rfl
    rw [this, combinedExponent_apply_castLE, restrictBase_apply]
  · have : m = (⟨m, by omega⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
    rw [this, combinedExponent_apply_vertical, verticalExponent_apply]

lemma combinedExponent_add (hj : j ≤ n) (J J' : Fin j →₀ ℕ) (I I' : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    combinedExponent hj (J + J') (I + I') = combinedExponent hj J I + combinedExponent hj J' I' := by
  simp only [combinedExponent, Finsupp.mapDomain_add]; abel

lemma combinedExponent_zero (hj : j ≤ n) : combinedExponent hj (0 : Fin j →₀ ℕ) (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) = 0 := by simp [combinedExponent]

lemma restrictBase_add (hj : j ≤ n) (K K' : Fin n →₀ ℕ) : restrictBase hj (K + K') = restrictBase hj K + restrictBase hj K' := by
  ext m; simp [restrictBase_apply]

lemma verticalExponent_add (K K' : Fin n →₀ ℕ) : verticalExponent (j := j) (K + K') = verticalExponent K + verticalExponent K' := by
  ext m; simp [verticalExponent_apply]

lemma combinedExponent_eq_zero_iff (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : combinedExponent hj J I = 0 ↔ J = 0 ∧ I = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← restrictBase_combinedExponent hj J I, h]; ext; simp [restrictBase_apply]
    · rw [← verticalExponent_combinedExponent hj J I, h]; ext; simp [verticalExponent_apply]
  · rintro ⟨rfl, rfl⟩; exact combinedExponent_zero hj

lemma eq_and_eq_of_combinedExponent_eq (hj : j ≤ n) {J J' : Fin j →₀ ℕ} {I I' : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ} (h : combinedExponent hj J I = combinedExponent hj J' I') :
    J = J' ∧ I = I' := by
  refine ⟨?_, ?_⟩
  · rw [← restrictBase_combinedExponent hj J I, h, restrictBase_combinedExponent]
  · rw [← verticalExponent_combinedExponent hj J I, h, verticalExponent_combinedExponent]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n)

lemma coeff_fiberCoeff (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (frameCoeff hj F I) = coeff (combinedExponent hj J I) F := rfl

lemma fiberCoeff_add (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : frameCoeff hj (f + g) I = frameCoeff hj f I + frameCoeff hj g I := by
  ext J; simp [coeff_fiberCoeff]

lemma fiberCoeff_zero (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : frameCoeff hj (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = 0 := by
  ext J; simp [coeff_fiberCoeff]

lemma fiberCoeff_one (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : frameCoeff hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = if I = 0 then 1 else 0 := by
  classical
  refine MvPowerSeries.ext fun J => ?_
  rw [coeff_fiberCoeff, coeff_one]
  split_ifs with h1 h2 h2
  · rw [coeff_one, if_pos ((combinedExponent_eq_zero_iff hj J I).1 h1).1]
  · exact absurd ((combinedExponent_eq_zero_iff hj J I).1 h1).2 h2
  · rw [coeff_one, if_neg]; intro hJ; exact h1 ((combinedExponent_eq_zero_iff hj J I).2 ⟨hJ, h2⟩)
  · simp

lemma fiberCoeff_mul (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    frameCoeff hj (f * g) I = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, frameCoeff hj f q.1 * frameCoeff hj g q.2 := by
  classical
  ext J
  rw [coeff_fiberCoeff, map_sum, coeff_mul]
  simp_rw [coeff_mul, coeff_fiberCoeff]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((verticalExponent x.1, verticalExponent x.2), (restrictBase hj x.1, restrictBase hj x.2)))
    (fun y => (combinedExponent hj y.2.1 y.1.1, combinedExponent hj y.2.2 y.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← verticalExponent_add, ← restrictBase_add, hx, verticalExponent_combinedExponent, restrictBase_combinedExponent]; exact ⟨rfl, rfl⟩
  · intro y hy
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← combinedExponent_add, hy.1, hy.2]
  · intro x _
    simp [combinedExponent_restrictBase_verticalExponent]
  · intro y _
    simp [verticalExponent_combinedExponent, restrictBase_combinedExponent]
  · intro x _
    simp only [combinedExponent_restrictBase_verticalExponent]

lemma fiberCoeff_extendVars (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : frameCoeff hj (extendVars hj g) I = if I = 0 then g else 0 := by
  classical
  ext J
  rw [coeff_fiberCoeff, coeff_extendVars]
  have hR : SupportedInBase j (combinedExponent hj J I) ↔ I = 0 := by
    constructor
    · intro h
      ext v
      rw [← combinedExponent_apply_vertical hj J I v]
      by_contra hne
      have := h v.1 (Finsupp.mem_support_iff.2 hne)
      have := v.2
      omega
    · rintro rfl
      rw [combinedExponent, Finsupp.mapDomain_zero, add_zero]; exact supportedInBase_mapDomain_castLE hj J
  by_cases h : I = 0
  · rw [if_pos (hR.2 h), if_pos h, restrictBase_combinedExponent]
  · rw [if_neg (fun h' => h (hR.1 h')), if_neg h]; simp

lemma fiberCoeff_X_vertical (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    frameCoeff hj (X v.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = if I = Finsupp.single v 1 then 1 else 0 := by
  classical
  ext J
  rw [coeff_fiberCoeff, coeff_X]
  have hc : combinedExponent hj 0 (Finsupp.single v 1) = Finsupp.single v.1 1 := by
    simp [combinedExponent, Finsupp.mapDomain_single]
  by_cases h : combinedExponent hj J I = Finsupp.single v.1 1
  · rw [if_pos h]
    rw [← hc] at h
    obtain ⟨rfl, rfl⟩ := eq_and_eq_of_combinedExponent_eq hj h
    simp
  · rw [if_neg h]
    split_ifs with h2
    · subst h2
      rw [coeff_one, if_neg]
      rintro rfl; exact h hc
    · simp

lemma norm_coeff_fiberCoeff_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    ‖coeff J (frameCoeff hj f I)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _

lemma hasBoundedCoeffs_fiberCoeff {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeff hj f I) :=
  ⟨_, norm_coeff_fiberCoeff_le hj hf I⟩

lemma supNorm_fiberCoeff_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (frameCoeff hj f I) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (norm_coeff_fiberCoeff_le hj hf I)

lemma coeff_eq_coeff_fiberCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (K : Fin n →₀ ℕ) : coeff K f = coeff (restrictBase hj K) (frameCoeff hj f (verticalExponent K)) := by
  rw [coeff_fiberCoeff, combinedExponent_restrictBase_verticalExponent]

lemma supNorm_eq_iSup_supNorm_fiberCoeff {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm f = ⨆ I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ, Desingularization.NonarchimedeanAnalysis.supNorm (frameCoeff hj f I) := by
  have hb : BddAbove (Set.range fun I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ => Desingularization.NonarchimedeanAnalysis.supNorm (frameCoeff hj f I)) :=
    ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, by rintro _ ⟨I, rfl⟩; exact supNorm_fiberCoeff_le hj hf I⟩
  apply le_antisymm
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (le_ciSup hb 0)) fun K => ?_
    rw [coeff_eq_coeff_fiberCoeff hj f K]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberCoeff hj hf _) _).trans (le_ciSup hb _)
  · exact ciSup_le fun I => supNorm_fiberCoeff_le hj hf I
end

end Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions
