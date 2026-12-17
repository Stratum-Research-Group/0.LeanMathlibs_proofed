import Desingularization.SemistableReduction.LevelSubgroups.ResidueHomomorphism
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  {j : ℕ}

lemma norm_prod_pow_le_one {u : Fin j → F} (hu : ∀ m, ‖u m‖ ≤ 1) (I : Fin j → Fin p) :
    ‖∏ m, u m ^ (I m : ℕ)‖ ≤ 1 :=
  norm_prod_le_one _ _ fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu m)

lemma residue_sum_monomial_mul_pow {u : Fin j → F} (hu : ∀ m, ‖u m‖ ≤ 1) (a : (Fin j → Fin p) → F) (ha : ∀ I, ‖a I‖ ≤ 1) :
    residue (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) = ∑ I, (∏ m, residue (u m) ^ (I m : ℕ)) * residue (a I) ^ p := by
  have hap : ∀ I, ‖a I ^ p‖ ≤ 1 := fun I => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha I)
  rw [residue_sum _ _ fun I _ => by
    rw [norm_mul]; exact mul_le_one₀ (norm_prod_pow_le_one hu I) (norm_nonneg _) (hap I)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [residue_mul (norm_prod_pow_le_one hu I) (hap I), residue_pow (ha I),
    residue_prod _ _ fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu m)]
  congr 1
  exact Finset.prod_congr rfl fun m _ => residue_pow (hu m) _

lemma isPBasis_residue {u : Fin j → F} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : UnipotentFrames.IsPBasis p (fun i => residue (u i)) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  haveI : NeZero p := ⟨hp0⟩
  have hu : ∀ m, ‖u m‖ ≤ 1 := fun m => (h.2 (fun _ => 0) (fun _ => 0)).2 m
  have hle : ∀ (a : (Fin j → Fin p) → F) J, ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p‖ ≤ 1 → ‖a J‖ ≤ 1 :=
    fun a J hz => (pow_le_one_iff_of_nonneg (norm_nonneg _) hp0).1 ((h.2 a J).1.trans hz)
  intro y
  obtain ⟨z, hz, rfl⟩ := exists_residue_eq y
  obtain ⟨a, ha⟩ := h.1 z
  have hab : ∀ J, ‖a J‖ ≤ 1 := fun J => hle a J (ha ▸ hz)
  refine ⟨fun I => residue (a I), by rw [ha, residue_sum_monomial_mul_pow hu a hab], ?_⟩
  intro b hb
  choose b' hb'1 hb'2 using fun I => exists_residue_eq (b I)
  funext J
  have hsub : ∀ I, ‖a I - b' I‖ ≤ 1 := fun I => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hab I) (by rw [norm_neg]; exact hb'1 I))
  set w := ∑ I, (∏ m, u m ^ (I m : ℕ)) * (a I - b' I) ^ p with hw
  have hw' : w = z - ∑ I, (∏ m, u m ^ (I m : ℕ)) * b' I ^ p := by
    rw [hw, ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [sub_pow_char, mul_sub]
  have hb'z : ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * b' I ^ p‖ ≤ 1 :=
    norm_sum_le_one _ _ fun I _ => by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (norm_prod_pow_le_one hu I) (by positivity) (pow_le_one₀ (norm_nonneg _) (hb'1 I))
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hw', sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz (by rw [norm_neg]; exact hb'z))
  have hw0 : residue w = 0 := by
    rw [hw', residue_sub hz hb'z, residue_sum_monomial_mul_pow hu b' hb'1, hb]
    simp only [hb'2, sub_self]
  have hlt : ‖w‖ < 1 := (residue_eq_zero_iff hw1).1 hw0
  have hJ : ‖a J - b' J‖ < 1 := by
    have h1 : ‖a J - b' J‖ ^ p < 1 := lt_of_le_of_lt (h.2 (fun I => a I - b' I) J).1 hlt
    by_contra hc
    push_neg at hc
    exact absurd h1 (not_lt.2 (one_le_pow₀ hc))
  rw [← hb'2 J]
  exact (residue_congr (hab J) (hb'1 J) hJ).symm

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
