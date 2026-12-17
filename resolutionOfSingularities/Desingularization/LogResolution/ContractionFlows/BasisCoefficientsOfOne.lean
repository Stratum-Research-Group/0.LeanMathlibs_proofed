import Desingularization.LogResolution.ContractionFlows.OrthonormalBasisCoefficients
open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

lemma dimension_pos : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    have := hB.eq_sum_subst_basisCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one (σ := Fin j) (E := P))
    simp at this
  · exact h

lemma one_eq_sum_basisCoeffs : (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ i, subst w (basisCoeffs hB 1 i) * bas i := hB.eq_sum_subst_basisCoeffs_mul Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one

lemma supNorm_basisCoeffs_one_le (i : Fin d) : Desingularization.NonarchimedeanAnalysis.supNorm (basisCoeffs hB 1 i) ≤ 1 := by
  have := hB.orth _ (hB.hasBoundedCoeffs_basisCoeffs 1) i
  rwa [← hB.one_eq_sum_basisCoeffs, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one] at this

lemma exists_basisCoeffs_one_hasConstantNorm : ∃ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (basisCoeffs hB 1 l) ∧ ‖constantCoeff (basisCoeffs hB 1 l)‖ = 1 := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hB.dimension_pos⟩, Finset.mem_univ _⟩
  have h1 := congrArg constantCoeff hB.one_eq_sum_basisCoeffs
  rw [map_one, map_sum] at h1
  obtain ⟨l, -, hl⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun i => constantCoeff (subst w (basisCoeffs hB 1 i) * bas i))
  rw [← h1, norm_one, map_mul, hB.constantCoeff_subst, norm_mul] at hl
  have hb : ‖constantCoeff (bas l)‖ ≤ 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hB.int l 0
  have hE : ‖constantCoeff (basisCoeffs hB 1 l)‖ ≤ 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB.hasBoundedCoeffs_basisCoeffs 1 l) 0).trans (hB.supNorm_basisCoeffs_one_le l)
  have heq : ‖constantCoeff (basisCoeffs hB 1 l)‖ = 1 := by
    refine le_antisymm hE ?_
    calc (1 : ℝ) ≤ _ := hl
      _ ≤ ‖constantCoeff (basisCoeffs hB 1 l)‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := mul_one _
  refine ⟨l, ⟨?_, fun I => ?_⟩, heq⟩
  · intro h0; rw [h0, norm_zero] at heq; exact zero_ne_one heq
  · rw [heq]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB.hasBoundedCoeffs_basisCoeffs 1 l) I).trans (hB.supNorm_basisCoeffs_one_le l)

theorem supNorm_subst {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.supNorm (subst w g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  refine le_antisymm (hB.supNorm_subst_le hg) ?_
  obtain ⟨l, hl, hl1⟩ := hB.exists_basisCoeffs_one_hasConstantNorm
  have hc := hB.basisCoeffs_subst_mul hg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one (σ := Fin j) (E := P))
  have hsp := hB.eq_sum_subst_basisCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_subst hg) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one (σ := Fin j) (E := P)))
  rw [hc] at hsp
  have ho := hB.orth (fun i => g * basisCoeffs hB 1 i) (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg (hB.hasBoundedCoeffs_basisCoeffs 1 i)) l
  rw [← hsp, mul_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hg (hB.hasBoundedCoeffs_basisCoeffs 1 l), Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.supNorm_of_hasConstantNorm hl, hl1,
    mul_one] at ho
  exact ho

lemma eq_of_subst_eq {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (h : subst w f = subst w g) : f = g := by
  have := hB.supNorm_subst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg)
  rw [hB.subst_sub hf hg, h, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) this.symm)

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber
