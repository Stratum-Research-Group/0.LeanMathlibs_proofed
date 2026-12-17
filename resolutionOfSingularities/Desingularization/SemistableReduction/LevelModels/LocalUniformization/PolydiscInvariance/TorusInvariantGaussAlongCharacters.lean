import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PolynomialOverAdjoinOthers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
universe u

namespace DegreeSlice
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} {K₀ : IntermediateField k K}

theorem coeff_mul_radiusPow_le_of_vars_subset (hG : GaussExtensionProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) {χ : Fin j → K} (hV : IsPurelyTranscendentalBy K₀.val χ) (η : SeminormPoint vk K) (hv : η.R = ⊤)
    (hT : ∀ i, ∃ q : LocalPresentation vk K, IsInvariantUnderUnitPolydisc η q.τ ∧ IsTorusPresentation K₀ χ i q) (S : Finset (Fin j)) :
    ∀ F : MvPolynomial (Fin j) K₀, (∀ m, F.coeff m ≠ 0 → ∀ a ∉ S, m a = 0) → ∀ d,
      η.v ((F.coeff d : K₀) : K) * radiusPow (fun i => η.v (χ i)) d ≤ η.v (MvPolynomial.eval₂ (K₀.val : K₀ →+* K) χ F) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro F hF d
    by_cases hd : F.coeff d = 0
    · rw [hd, ZeroMemClass.coe_zero, toFun_zero, zero_mul]; exact η.nonneg _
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
    · rw [hd, ZeroMemClass.coe_zero, toFun_zero, zero_mul]; exact η.nonneg _
    · have hGS : ∀ m, (degreeSlice F i₀ (d i₀)).coeff m ≠ 0 → ∀ a ∉ S, m a = 0 := by
        intro m hm a ha
        obtain ⟨hm0, hm1⟩ := coeff_update_ne_zero_of_coeff_degreeSlice_ne_zero hm
        by_cases hai : a = i₀
        · rw [hai]; exact hm0
        · have := hF _ hm1 a (by simp [hai, ha])
          rwa [Finsupp.update_apply, if_neg hai] at this
      have h1 := ih (degreeSlice F i₀ (d i₀)) hGS (Finsupp.erase i₀ d)
      have hc : (degreeSlice F i₀ (d i₀)).coeff (Finsupp.erase i₀ d) = F.coeff d := by
        rw [coeff_degreeSlice, if_pos Finsupp.erase_same, ← eq_update_of_erase_eq rfl rfl]
      rw [hc] at h1
      have h2 := coeff_mul_pow_le_eval₂_adjoinOthers hG hWeightedBoundProperties hV η hv i₀ (hT i₀) (toPolynomialOver F χ i₀) (d i₀)
      rw [coeff_toPolynomialOver F χ i₀ (d i₀) (le_degreeIn_of_coeff_ne_zero hd), eval₂_toPolynomialOver] at h2
      have hr : radiusPow (fun i => η.v (χ i)) d = η.v (χ i₀) ^ (d i₀) * radiusPow (fun i => η.v (χ i)) (Finsupp.erase i₀ d) := by
        unfold radiusPow; exact (Finsupp.mul_prod_erase' d i₀ _ (fun _ => pow_zero _)).symm
      rw [hr, mul_comm (η.v (χ i₀) ^ (d i₀)), ← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (η.nonneg _) _)) h2

end DegreeSlice

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem torusInvariantIsGaussAlongCharacters_of_gaussExtension (hG : GaussExtensionProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) : TorusInvariantIsGaussAlongCharacters vk := by
  intro K _ _ j K₀ χ η A R₀ P hS F d
  have hT : ∀ i, ∃ q : LocalPresentation vk K, IsInvariantUnderUnitPolydisc η q.τ ∧ IsTorusPresentation K₀ χ i q := fun i => by
    obtain ⟨p, hp, ht⟩ := hS.exists_isTorusPresentation i
    obtain ⟨S, hFam⟩ := hS.fam p hp
    exact ⟨p, hFam.isInvariantUnderUnitPolydisc, ht⟩
  exact DegreeSlice.coeff_mul_radiusPow_le_of_vars_subset hG hWeightedBoundProperties hS.vars η hS.val hT Finset.univ F (fun m _ a ha => absurd (Finset.mem_univ a) ha) d

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
