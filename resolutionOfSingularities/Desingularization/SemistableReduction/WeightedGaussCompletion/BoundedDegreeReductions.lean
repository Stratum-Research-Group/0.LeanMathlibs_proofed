import Desingularization.SemistableReduction.WeightedGaussCompletion.SimpleRootSetupOfClosure
import Desingularization.SemistableReduction.WeightedGaussCompletion.AdjoinExtensionBasis
import Desingularization.SemistableReduction.AdditivePolynomials.InitialReductions
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

theorem totalDegree_linearSubst_le {R : Type u} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (Q : MvPolynomial (Fin m) R) : (linearSubst A Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [linearSubst, MvPolynomial.aeval_monomial, Finsupp.prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have h1 : ∀ a, (∑ l, MvPolynomial.C (A a l) * MvPolynomial.X l :
      MvPolynomial (Fin m) R).totalDegree ≤ 1 :=
    fun a => (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        by_cases hR : Nontrivial R
        · rw [MvPolynomial.totalDegree_X]
        · rw [not_nontrivial_iff_subsingleton] at hR
          rw [Subsingleton.elim (MvPolynomial.X l : MvPolynomial (Fin m) R) 0]; simp))
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (MvPolynomial.le_totalDegree hα)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have := h1 i
  simp only at this ⊢
  nlinarith

open Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis in
theorem boundedTotalDegree_initialReductions {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) E) (hM : IsUnit M.det) (I : Set (MvPolynomial (Fin m) E)) (N : ℕ)
    (hI : ∀ G ∈ I, G.totalDegree ≤ N) : BoundedTotalDegree (initialReductions M I) := by
  have hspan : ∀ Q ∈ Submodule.span E I, Q.totalDegree ≤ N := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx => exact hI x hx
    | zero => simp
    | add x y _ _ hx hy => exact (MvPolynomial.totalDegree_add _ _).trans (max_le hx hy)
    | smul r x _ hx => exact (MvPolynomial.totalDegree_smul_le _ _).trans hx
  refine ⟨N, fun Gb hGb => ?_⟩
  obtain ⟨G, hG, hRed⟩ := hGb
  obtain ⟨Gt, hGt, rfl⟩ := exists_integral_lift_of_reduction hRed
  have hGG : G = linearSubst M⁻¹ (linearSubst M G) := by
    rw [linearSubst_linearSubst, Matrix.mul_nonsing_inv _ hM, linearSubst_one]
  have hG' : G.totalDegree ≤ N := by
    rw [hGG]; exact (totalDegree_linearSubst_le _ _).trans (hspan _ hG)
  refine (totalDegree_map_le _ Gt).trans ?_
  rw [← totalDegree_map_of_injective _ (normValuationSubring E).subtype_injective Gt, hGt]; exact hG'

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
