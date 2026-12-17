import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.ValuationCharts.GaussVariables
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isGaussVariable_of_isGaussTuple_of_ne_zero {F : IntermediateField k Ω} {t : Ω} {ρ : ℝ≥0} (hG : IsGaussTuple (normValuation Ω) F.val ![t] ![ρ]) (ht : t ≠ 0) :
    LocalMonomialization.IsGaussVariable (normValuation Ω) F t := by
  classical
  refine ⟨ht, fun G hGK i => ?_⟩
  let q : MvPolynomial (Fin 1) F := ∑ j ∈ G.support, monomial (Finsupp.single 0 j) ⟨G.coeff j, hGK j⟩
  have hq : eval₂ (F.val : F →+* Ω) ![t] q = G.eval t := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [q, eval₂_sum, eval₂_monomial, Finsupp.prod_single_index, pow_zero]
    rfl
  have hc : q.coeff (Finsupp.single 0 i) = ⟨G.coeff i, hGK i⟩ := by
    simp only [q, coeff_sum, coeff_monomial, (Finsupp.single_injective (0 : Fin 1)).eq_iff]
    rw [Finset.sum_ite_eq' G.support i]
    split_ifs with hi
    · rfl
    · exact Subtype.ext (by simp [Polynomial.notMem_support_iff.1 hi])
  have h := hG.2 q (Finsupp.single 0 i)
  rw [hq, hc] at h
  have hn : normValuation Ω t = ρ := by have := hG.1 0; simpa using this
  simpa [hn, Fin.prod_univ_one] using h

theorem isGaussVariable_of_isGaussTuple_of_pos {F : IntermediateField k Ω} {t : Ω} {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hG : IsGaussTuple (normValuation Ω) F.val ![t] ![ρ]) : LocalMonomialization.IsGaussVariable (normValuation Ω) F t := by
  refine isGaussVariable_of_isGaussTuple_of_ne_zero hG fun h0 => ?_
  have hn : normValuation Ω t = ρ := by have := hG.1 0; simpa using this
  rw [h0, map_zero] at hn
  exact hρ.ne hn

theorem adjoinTuple_singleton_eq_sup (L : IntermediateField k Ω) (t : Ω) : adjoinTuple L ![t] = L ⊔ k⟮t⟯ := by
  show L ⊔ adjoin k (Set.range ![t]) = L ⊔ adjoin k {t}
  congr 2
  ext x; simp [eq_comm]

variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem corank_sup_adjoin_eq_of_isGaussVariable {L : IntermediateField k Ω} (hEL : IsSmallFiniteTypeOverGround κg L) (hHasLocalMonomialization : HasLocalMonomialization κg (normValuation Ω) L) {u₀ : Ω}
    (hG : LocalMonomialization.IsGaussVariable (normValuation Ω) L u₀) : corank κg (L ⊔ k⟮u₀⟯) = corank κg L := by
  obtain ⟨A, hA⟩ := hEL.1
  obtain ⟨C, hCG, -, -⟩ := hHasLocalMonomialization A hA ∅ (by simp)
  exact (corank_sup_adjoin_of_isGaussVariable hCG hG).1

theorem isFull_sup_adjoin_of_isGaussTuple {L : IntermediateField k Ω} (hEL : IsSmallFiniteTypeOverGround κg L) (hF : IsFull (normValuation Ω) L) {u₀ : Ω} {ρ : ℝ≥0}
    (hρ : 0 < ρ) (hG : IsGaussTuple (normValuation Ω) L.val ![u₀] ![ρ]) : IsFull (normValuation Ω) (L ⊔ k⟮u₀⟯) := by
  have h := (isFull_iff_isFull_adjoinTuple hEL.1 (r := ![ρ]) (fun i => by fin_cases i; exact hρ) hG).1 hF
  rwa [adjoinTuple_singleton_eq_sup] at h

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
