import Desingularization.SemistableReduction.SncBlowups.GaussExtensionLiftDefs
import Desingularization.SemistableReduction.PolydiscInvariance.FamilyGaussExtension
import Desingularization.SemistableReduction.PolydiscInvariance.AdjoinVariables
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLiftToGaussExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem radiusPow_zero {σ : Type} (ρ : σ → ℝ) : radiusPow ρ 0 = 1 := Finsupp.prod_zero_index

theorem toFun_eval₂_lt_one_of_forall_coeff {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (hw : η'.R = ⊤) (i : K →ₐ[k] K') (v : Fin s → K') (P : MvPolynomial (Fin s) K)
    (h : ∀ d, η'.v (i (P.coeff d)) * radiusPow (fun a => η'.v (v a)) d < 1) :
    η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) < 1 := by
  classical
  by_cases hP : P.support.Nonempty
  · set t := P.support.sup' hP (fun d => η'.v (i (P.coeff d)) * radiusPow (fun a => η'.v (v a)) d) with ht_def
    have ht : t < 1 := (Finset.sup'_lt_iff hP).2 fun d _ => h d
    have h0 : 0 ≤ t := by
      obtain ⟨d, hd⟩ := hP
      exact le_trans (mul_nonneg (η'.nonneg _) (radiusPow_nonneg (fun a => η'.nonneg _) d))
        (Finset.le_sup' (fun d => η'.v (i (P.coeff d)) * radiusPow (fun a => η'.v (v a)) d) hd)
    refine lt_of_le_of_lt (toFun_eval₂_le hw i v P t h0 fun d => ?_) ht
    by_cases hd : d ∈ P.support
    · exact Finset.le_sup' (fun d => η'.v (i (P.coeff d)) * radiusPow (fun a => η'.v (v a)) d) hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, toFun_zero, zero_mul]; exact h0
  · rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hP
    rw [hP, MvPolynomial.eval₂_zero, toFun_zero]; exact one_pos

variable {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} {R : Subalgebra k K} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ}

theorem valuation_lt_one_of_lt_one_of_isGaussExtension (hη : η.R = ⊤) (hR₁' : η₁'.R = ⊤) (hc : ∀ a, 0 < c a ∧ c a < 1)
    (hcen : η.HasCenter R) (hcen₁ : η₁.HasCenter R) (hG : IsGaussExtension i v c η η') (hG₁ : IsGaussExtension i v c η₁ η₁')
    {g : K'} (hg : g ∈ Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v)) (hlt : η'.v g < 1) : η₁'.v g < 1 := by
  obtain ⟨P, hP, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v R g hg
  have h0 : η.v (P.coeff 0) < 1 := by
    have := hG.2.2.2 P (fun d => mem_ring_of_ring_eq_top hη _) 0
    rw [radiusPow_zero, mul_one] at this
    exact lt_of_le_of_lt this hlt
  have hnu : ¬ Desingularization.LogRegularModels.IsUnitIn R (P.coeff 0) := (hcen.2 _ (hP 0)).2.1 h0
  have h1 : η₁.v (P.coeff 0) < 1 := (hcen₁.2 _ (hP 0)).2.2 hnu
  have hvc : (fun a => η₁'.v (v a)) = c := funext hG₁.2.2.1
  refine toFun_eval₂_lt_one_of_forall_coeff hR₁' i v P fun d => ?_
  rw [← hG₁.1.2, hvc]
  by_cases hd : d = 0
  · subst hd; rw [radiusPow_zero, mul_one]; exact h1
  · obtain ⟨a, ha⟩ : ∃ a, d a ≠ 0 := by
      by_contra hh
      exact hd (Finsupp.ext fun a => not_not.1 fun h' => hh ⟨a, h'⟩)
    calc η₁.v (P.coeff d) * radiusPow c d ≤ 1 * c a :=
          mul_le_mul (hcen₁.2 _ (hP d)).1 (radiusPow_le_of_ne_zero (fun a => (hc a).1.le) (fun a => (hc a).2.le) d ha)
            (radiusPow_nonneg (fun a => (hc a).1.le) d) zero_le_one
      _ < 1 := by rw [one_mul]; exact (hc a).2

theorem toFun_eq_one_iff_of_isGaussExtension (hη : η.R = ⊤) (hη₁ : η₁.R = ⊤) (hR' : η'.R = ⊤) (hR₁' : η₁'.R = ⊤) (hc : ∀ a, 0 < c a ∧ c a < 1)
    (hcen : η.HasCenter R) (hcen₁ : η₁.HasCenter R) (hG : IsGaussExtension i v c η η') (hG₁ : IsGaussExtension i v c η₁ η₁')
    {g : K'} (hg : g ∈ Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v)) : η'.v g = 1 ↔ η₁'.v g = 1 := by
  have hc' : ∀ a, 0 < c a ∧ c a ≤ 1 := fun a => ⟨(hc a).1, (hc a).2.le⟩
  have b1 := toFun_le_one_of_mem_adjoin hG hc' hR' hcen g hg
  have b2 := toFun_le_one_of_mem_adjoin hG₁ hc' hR₁' hcen₁ g hg
  constructor
  · intro h
    by_contra hn
    have := valuation_lt_one_of_lt_one_of_isGaussExtension hη₁ hR' hc hcen₁ hcen hG₁ hG hg (lt_of_le_of_ne b2 hn)
    rw [h] at this; exact lt_irrefl _ this
  · intro h
    by_contra hn
    have := valuation_lt_one_of_lt_one_of_isGaussExtension hη hR₁' hc hcen hcen₁ hG hG₁ hg (lt_of_le_of_ne b1 hn)
    rw [h] at this; exact lt_irrefl _ this

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLiftToGaussExtension
