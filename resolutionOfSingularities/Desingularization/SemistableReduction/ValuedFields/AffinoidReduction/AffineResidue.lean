import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ReductionNonzero
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_finsetProd_le {M : ℕ} {x : Fin M → P} (hx : ∀ a, ‖x a‖ ≤ 1) (I : Fin M →₀ ℕ) :
    ‖I.prod fun a e => x a ^ e‖ ≤ 1 := by
  rw [Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)

lemma residue_affine (K' : Subfield P) {M : ℕ} (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (y : stalk P)
    (c : MvPowerSeries (Fin M) P) (hcR : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) (hcK : ∀ I, coeff I c ∈ K' ∧ ‖coeff I c‖ ≤ 1)
    (hev : evalAt x c = y) :
    restriction y ∈ IntermediateField.adjoin (restrictedSubring K') (range fun a => restriction (⟨x a, mem_integers.2 (hx a)⟩ : stalk P)) := by
  classical
  set A := IntermediateField.adjoin (restrictedSubring K') (range fun a => restriction (⟨x a, mem_integers.2 (hx a)⟩ : stalk P))
  set t : (Fin M →₀ ℕ) → P := fun I => coeff I c * I.prod fun a e => x a ^ e with ht
  have hS := hcR (1 / 2) (by norm_num)
  set S := hS.toFinset
  let xo : Fin M → stalk P := fun a => ⟨x a, mem_integers.2 (hx a)⟩
  let co : (Fin M →₀ ℕ) → stalk P := fun I => ⟨coeff I c, mem_integers.2 (hcK I).2⟩
  let fin : stalk P := ∑ I ∈ S, co I * ∏ a ∈ I.support, xo a ^ I a
  have hfin : (fin : P) = ∑ I ∈ S, t I := by
    simp only [fin, ht, Finsupp.prod]
    rw [← valuationSubringInclusion_apply, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_prod]
    simp only [map_pow]; rfl
  have hmemfin : restriction fin ∈ A := by
    simp only [fin, map_sum, map_mul, map_prod, map_pow]
    refine sum_mem fun I _ => mul_mem ?_ (prod_mem fun a _ => pow_mem ?_ _)
    · exact IntermediateField.algebraMap_mem A ⟨restriction (co I), residue_mem_residueSubfield _ (hcK I).1⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  by_cases hsum : Summable t
  · have hsplit := hsum.sum_add_tsum_compl (s := S)
    have htail : ‖∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I‖ ≤ 1 / 2 := by
      refine norm_tsum_le_of_le (by norm_num) fun I => ?_
      have hI : ‖coeff (I : Fin M →₀ ℕ) c‖ < 1 / 2 := by
        have := I.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, S, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, not_le] at this
        exact this
      simp only [ht, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_finsetProd_le hx _)).trans hI.le
    have hy : (y : P) = (fin : P) + ∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I := by
      rw [hfin, hsplit, ← hev]; rfl
    have : restriction y = restriction fin := by
      rw [residue_eq_iff, hy, add_sub_cancel_left]
      exact htail.trans_lt (by norm_num)
    rw [this]; exact hmemfin
  · have hy : (y : P) = 0 := by rw [← hev]; exact tsum_eq_zero_of_not_summable hsum
    have : y = 0 := Subtype.ext hy
    have h0 : restriction (0 : stalk P) = 0 := map_zero (IsLocalRing.residue (stalk P))
    rw [this, h0]; exact zero_mem _

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
