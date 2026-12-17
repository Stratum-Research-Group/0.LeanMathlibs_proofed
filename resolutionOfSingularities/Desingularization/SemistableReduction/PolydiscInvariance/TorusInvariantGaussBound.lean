import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.UnivariateReduction
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
universe u

namespace UnivariateSlices
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {K₀ : IntermediateField k K}

theorem coeff_mul_radiusPow_le_eval₂_of_vars_subset (hG : GaussExtensionProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) {χ : Fin j → K} (hV : IsPureTranscendentalExtension K₀.val χ) (η : Desingularization.LogRegularModels.SeminormPoint k K) (hv : η.R = ⊤)
    (hT : ∀ i, ∃ q : LocalPresentation k K, IsInvariantUnderUnitPolydisc η q.τ ∧ IsCoordinateTorus K₀ χ i q) (S : Finset (Fin j)) :
    ∀ F : MvPolynomial (Fin j) K₀, (∀ m, F.coeff m ≠ 0 → ∀ a ∉ S, m a = 0) → ∀ d,
      η.v ((F.coeff d : K₀) : K) * radiusPow (fun i => η.v (χ i)) d ≤ η.v (MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ F) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro F hF d
    by_cases hd : F.coeff d = 0
    · rw [hd, ZeroMemClass.coe_zero, seminormPoint_toFun_zero, zero_mul]; exact η.nonneg _
    · have hd0 : d = 0 := by ext a; exact hF d hd a (Finset.notMem_empty a)
      have hFC : F = MvPolynomial.C (F.coeff 0) := by
        refine MvPolynomial.ext _ _ fun m => ?_
        rw [MvPolynomial.coeff_C]; split_ifs with hm
        · rw [hm]
        · by_contra hne
          exact hm (by ext a; rw [hF m hne a (Finset.notMem_empty a)]; rfl)
      subst hd0
      rw [show radiusPow (fun i => η.v (χ i)) 0 = 1 from Finsupp.prod_zero_index, mul_one]
      conv_rhs => rw [hFC]
      rw [MvPolynomial.eval₂_C]; rfl
  | @insert i₀ S hi₀ ih =>
    intro F hF d
    by_cases hd : F.coeff d = 0
    · rw [hd, ZeroMemClass.coe_zero, seminormPoint_toFun_zero, zero_mul]; exact η.nonneg _
    · have hGS : ∀ m, (sliceOfDegree F i₀ (d i₀)).coeff m ≠ 0 → ∀ a ∉ S, m a = 0 := by
        intro m hm a ha
        obtain ⟨hm0, hm1⟩ := coeff_update_ne_zero_of_coeff_sliceOfDegree_ne_zero hm
        by_cases hai : a = i₀
        · rw [hai]; exact hm0
        · have := hF _ hm1 a (by simp [hai, ha])
          rwa [Finsupp.update_apply, if_neg hai] at this
      have h1 := ih (sliceOfDegree F i₀ (d i₀)) hGS (Finsupp.erase i₀ d)
      have hc : (sliceOfDegree F i₀ (d i₀)).coeff (Finsupp.erase i₀ d) = F.coeff d := by
        rw [coeff_sliceOfDegree, if_pos Finsupp.erase_same, ← eq_update_of_apply_of_erase rfl rfl]
      rw [hc] at h1
      have h2 := coeff_mul_pow_le_eval₂_adjoinOthers hG hWeightedBoundProperties hV η hv i₀ (hT i₀) (toUnivariate F χ i₀) (d i₀)
      rw [coeff_toUnivariate F χ i₀ (d i₀) (le_degreeInVar_of_coeff_ne_zero hd), eval₂_toUnivariate] at h2
      have hr : radiusPow (fun i => η.v (χ i)) d = η.v (χ i₀) ^ (d i₀) * radiusPow (fun i => η.v (χ i)) (Finsupp.erase i₀ d) := by
        unfold radiusPow; exact (Finsupp.mul_prod_erase' d i₀ _ (fun _ => pow_zero _)).symm
      rw [hr, mul_comm (η.v (χ i₀) ^ (d i₀)), ← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (η.nonneg _) _)) h2

end UnivariateSlices

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem gaussBoundOfTorusInvariant (hG : GaussExtensionProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) : GaussBoundOfTorusInvariant k := by
  intro K _ _ j K₀ χ η A R₀ P hS F d
  have hT : ∀ i, ∃ q : LocalPresentation k K, IsInvariantUnderUnitPolydisc η q.τ ∧ IsCoordinateTorus K₀ χ i q := fun i => by
    obtain ⟨p, hp, ht⟩ := hS.exists_isCoordinateTorus i
    obtain ⟨S, hFam⟩ := hS.fam p hp
    exact ⟨p, hFam.fixes_valuation, ht⟩
  exact UnivariateSlices.coeff_mul_radiusPow_le_eval₂_of_vars_subset hG hWeightedBoundProperties hS.vars η hS.val hT Finset.univ F (fun m _ a ha => absurd (Finset.mem_univ a) ha) d

end Desingularization.SemistableReduction.CubeTranslations
