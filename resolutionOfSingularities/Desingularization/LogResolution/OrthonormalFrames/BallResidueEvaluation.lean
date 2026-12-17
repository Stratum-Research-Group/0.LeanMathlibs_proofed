import Desingularization.LogResolution.OrthonormalFrames.TranscendentalEvaluation
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_finsuppProd_pow_le_one {M : ℕ} {x : Fin M → P} (hx : ∀ a, ‖x a‖ ≤ 1) (I : Fin M →₀ ℕ) :
    ‖I.prod fun a e => x a ^ e‖ ≤ 1 := by
  rw [Finsupp.prod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx a)

lemma ballResidue_evalTsum_mem_adjoin (K' : Subfield P) {M : ℕ} (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
    (c : MvPowerSeries (Fin M) P) (hcR : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hcK : ∀ I, coeff I c ∈ K' ∧ ‖coeff I c‖ ≤ 1)
    (hev : Desingularization.NonarchimedeanAnalysis.evalTsum x c = y) :
    ballResidue y ∈ IntermediateField.adjoin (residueSubfield K') (range fun a => ballResidue (⟨x a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hx a)⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) := by
  classical
  set A := IntermediateField.adjoin (residueSubfield K') (range fun a => ballResidue (⟨x a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hx a)⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))
  set t : (Fin M →₀ ℕ) → P := fun I => coeff I c * I.prod fun a e => x a ^ e with ht
  have hS := hcR (1 / 2) (by norm_num)
  set S := hS.toFinset
  let xo : Fin M → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun a => ⟨x a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hx a)⟩
  let co : (Fin M →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun I => ⟨coeff I c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hcK I).2⟩
  let fin : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := ∑ I ∈ S, co I * ∏ a ∈ I.support, xo a ^ I a
  have hfin : (fin : P) = ∑ I ∈ S, t I := by
    simp only [fin, ht, Finsupp.prod]
    rw [← unitBallInclusion_apply, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_prod]
    simp only [map_pow]; rfl
  have hmemfin : ballResidue fin ∈ A := by
    simp only [fin, map_sum, map_mul, map_prod, map_pow]
    refine sum_mem fun I _ => mul_mem ?_ (prod_mem fun a _ => pow_mem ?_ _)
    · exact IntermediateField.algebraMap_mem A ⟨ballResidue (co I), ballResidue_mem_residueSubfield _ (hcK I).1⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  by_cases hsum : Summable t
  · have hsplit := hsum.sum_add_tsum_compl (s := S)
    have htail : ‖∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I‖ ≤ 1 / 2 := by
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by norm_num) fun I => ?_
      have hI : ‖coeff (I : Fin M →₀ ℕ) c‖ < 1 / 2 := by
        have := I.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, S, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, not_le] at this
        exact this
      simp only [ht, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_finsuppProd_pow_le_one hx _)).trans hI.le
    have hy : (y : P) = (fin : P) + ∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I := by
      rw [hfin, hsplit, ← hev]; rfl
    have hrs : ballResidue y = ballResidue fin := by
      rw [ballResidue_eq_iff, hy, add_sub_cancel_left]
      exact htail.trans_lt (by norm_num)
    rw [hrs]
    exact hmemfin
  · have hy : (y : P) = 0 := by
      rw [← hev]
      exact tsum_eq_zero_of_not_summable hsum
    have hy0 : y = 0 := Subtype.ext hy
    have h0 : ballResidue (0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) = 0 := map_zero (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))
    rw [hy0, h0]
    exact zero_mem _

end Desingularization.LogResolution.DeckTransformations.BallResidues
