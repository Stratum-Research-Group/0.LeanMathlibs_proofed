import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
import Desingularization.LogResolution.AdditivePolynomials.SupportedBelow
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity

section
variable {n j : ℕ}

noncomputable def verticalExponent (I : Fin n →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

lemma verticalExponent_apply (I : Fin n →₀ ℕ) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : verticalExponent I m = I m.1 := rfl

noncomputable def combineExponent (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I

lemma combineExponent_apply_castLE (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (m : Fin j) :
    combineExponent hj J I (Fin.castLE hj m) = J m := by
  rw [combineExponent, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj), Finsupp.mapDomain_of_notMem_range,
    add_zero]
  rintro ⟨v, hv⟩
  have h1 := v.2
  have h2 := m.2
  rw [hv, Fin.val_castLE] at h1
  omega

lemma combineExponent_apply_vertical (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :
    combineExponent hj J I v.1 = I v := by
  rw [combineExponent, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.mapDomain_of_notMem_range,
    zero_add]
  rintro ⟨m, hm⟩
  have h1 := v.2
  have h2 := m.2
  rw [← hm, Fin.val_castLE] at h1
  omega

lemma restrictBase_combineExponent (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : restrictBase hj (combineExponent hj J I) = J := by
  ext m; rw [restrictBase_apply, combineExponent_apply_castLE]

lemma verticalExponent_combineExponent (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : verticalExponent (combineExponent hj J I) = I := by
  ext m; rw [verticalExponent_apply, combineExponent_apply_vertical]

lemma combineExponent_restrictBase_verticalExponent (hj : j ≤ n) (K : Fin n →₀ ℕ) : combineExponent hj (restrictBase hj K) (verticalExponent K) = K := by
  ext m
  by_cases h : (m : ℕ) < j
  · have : m = Fin.castLE hj ⟨m, h⟩ := Fin.ext rfl
    rw [this, combineExponent_apply_castLE, restrictBase_apply]
  · have : m = (⟨m, by omega⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
    rw [this, combineExponent_apply_vertical, verticalExponent_apply]

lemma combineExponent_add (hj : j ≤ n) (J J' : Fin j →₀ ℕ) (I I' : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    combineExponent hj (J + J') (I + I') = combineExponent hj J I + combineExponent hj J' I' := by
  simp only [combineExponent, Finsupp.mapDomain_add]; abel

lemma combineExponent_zero (hj : j ≤ n) : combineExponent hj (0 : Fin j →₀ ℕ) (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) = 0 := by simp [combineExponent]

lemma restrictBase_add (hj : j ≤ n) (K K' : Fin n →₀ ℕ) : restrictBase hj (K + K') = restrictBase hj K + restrictBase hj K' := by
  ext m; simp [restrictBase_apply]

lemma verticalExponent_add (K K' : Fin n →₀ ℕ) : verticalExponent (j := j) (K + K') = verticalExponent K + verticalExponent K' := by
  ext m; simp [verticalExponent_apply]

lemma combineExponent_eq_zero_iff (hj : j ≤ n) (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : combineExponent hj J I = 0 ↔ J = 0 ∧ I = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← restrictBase_combineExponent hj J I, h]; ext; simp [restrictBase_apply]
    · rw [← verticalExponent_combineExponent hj J I, h]; ext; simp [verticalExponent_apply]
  · rintro ⟨rfl, rfl⟩; exact combineExponent_zero hj

lemma eq_and_eq_of_combineExponent_eq (hj : j ≤ n) {J J' : Fin j →₀ ℕ} {I I' : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ} (h : combineExponent hj J I = combineExponent hj J' I') :
    J = J' ∧ I = I' := by
  refine ⟨?_, ?_⟩
  · rw [← restrictBase_combineExponent hj J I, h, restrictBase_combineExponent]
  · rw [← verticalExponent_combineExponent hj J I, h, verticalExponent_combineExponent]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n)

lemma coeff_fiberCoeff (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (fiberCoeff hj F I) = coeff (combineExponent hj J I) F := rfl

lemma fiberCoeff_add (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeff hj (f + g) I = fiberCoeff hj f I + fiberCoeff hj g I := by
  ext J; simp [coeff_fiberCoeff]

lemma fiberCoeff_zero (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeff hj (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = 0 := by
  ext J; simp [coeff_fiberCoeff]

lemma fiberCoeff_one (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeff hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = if I = 0 then 1 else 0 := by
  classical
  refine MvPowerSeries.ext fun J => ?_
  rw [coeff_fiberCoeff, coeff_one]
  split_ifs with h1 h2 h2
  · rw [coeff_one, if_pos ((combineExponent_eq_zero_iff hj J I).1 h1).1]
  · exact absurd ((combineExponent_eq_zero_iff hj J I).1 h1).2 h2
  · rw [coeff_one, if_neg]; intro hJ; exact h1 ((combineExponent_eq_zero_iff hj J I).2 ⟨hJ, h2⟩)
  · simp

lemma fiberCoeff_mul (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (f * g) I = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, fiberCoeff hj f q.1 * fiberCoeff hj g q.2 := by
  classical
  ext J
  rw [coeff_fiberCoeff, map_sum, coeff_mul]
  simp_rw [coeff_mul, coeff_fiberCoeff]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((verticalExponent x.1, verticalExponent x.2), (restrictBase hj x.1, restrictBase hj x.2)))
    (fun y => (combineExponent hj y.2.1 y.1.1, combineExponent hj y.2.2 y.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← verticalExponent_add, ← restrictBase_add, hx, verticalExponent_combineExponent, restrictBase_combineExponent]; exact ⟨rfl, rfl⟩
  · intro y hy
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← combineExponent_add, hy.1, hy.2]
  · intro x _
    simp [combineExponent_restrictBase_verticalExponent]
  · intro y _
    simp [verticalExponent_combineExponent, restrictBase_combineExponent]
  · intro x _
    simp only [combineExponent_restrictBase_verticalExponent]

lemma fiberCoeff_baseToAll (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeff hj (baseToAll hj g) I = if I = 0 then g else 0 := by
  classical
  ext J
  rw [coeff_fiberCoeff, coeff_baseToAll]
  have hR : IsSupportedBelow j (combineExponent hj J I) ↔ I = 0 := by
    constructor
    · intro h
      ext v
      rw [← combineExponent_apply_vertical hj J I v]
      by_contra hne
      have := h v.1 (Finsupp.mem_support_iff.2 hne)
      have := v.2
      omega
    · rintro rfl
      rw [combineExponent, Finsupp.mapDomain_zero, add_zero]; exact isSupportedBelow_mapDomain_castLE hj J
  by_cases h : I = 0
  · rw [if_pos (hR.2 h), if_pos h, restrictBase_combineExponent]
  · rw [if_neg (fun h' => h (hR.1 h')), if_neg h]; simp

lemma fiberCoeff_X_vertical (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (X v.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = if I = Finsupp.single v 1 then 1 else 0 := by
  classical
  ext J
  rw [coeff_fiberCoeff, coeff_X]
  have hc : combineExponent hj 0 (Finsupp.single v 1) = Finsupp.single v.1 1 := by
    simp [combineExponent, Finsupp.mapDomain_single]
  by_cases h : combineExponent hj J I = Finsupp.single v.1 1
  · rw [if_pos h]
    rw [← hc] at h
    obtain ⟨rfl, rfl⟩ := eq_and_eq_of_combineExponent_eq hj h
    simp
  · rw [if_neg h]
    split_ifs with h2
    · subst h2
      rw [coeff_one, if_neg]
      rintro rfl; exact h hc
    · simp

lemma norm_coeff_fiberCoeff_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    ‖coeff J (fiberCoeff hj f I)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _

lemma hasBoundedCoeffs_fiberCoeff {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj f I) :=
  ⟨_, norm_coeff_fiberCoeff_le hj hf I⟩

lemma supNorm_fiberCoeff_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeff hj f I) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (norm_coeff_fiberCoeff_le hj hf I)

lemma coeff_eq_coeff_fiberCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (K : Fin n →₀ ℕ) : coeff K f = coeff (restrictBase hj K) (fiberCoeff hj f (verticalExponent K)) := by
  rw [coeff_fiberCoeff, combineExponent_restrictBase_verticalExponent]

lemma supNorm_eq_iSup_supNorm_fiberCoeff {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm f = ⨆ I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ, Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeff hj f I) := by
  have hb : BddAbove (Set.range fun I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ => Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeff hj f I)) :=
    ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, by rintro _ ⟨I, rfl⟩; exact supNorm_fiberCoeff_le hj hf I⟩
  apply le_antisymm
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (le_ciSup hb 0)) fun K => ?_
    rw [coeff_eq_coeff_fiberCoeff hj f K]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberCoeff hj hf _) _).trans (le_ciSup hb _)
  · exact ciSup_le fun I => supNorm_fiberCoeff_le hj hf I
end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion
