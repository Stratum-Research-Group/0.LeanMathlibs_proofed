import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.RationalRankOfImage
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem isGaussVariable_of_isGaussTuple {F : IntermediateField k Ω} {t : Ω} {ρ : ℝ≥0} (hG : IsGaussTuple (normValuation Ω) F.val ![t] ![ρ]) (ht : t ≠ 0) :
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

theorem adjoinTuple_single_eq_sup_adjoin (t : Ω) : adjoinTuple K ![t] = K ⊔ k⟮t⟯ := by
  show K ⊔ adjoin k (Set.range ![t]) = K ⊔ adjoin k {t}
  congr 2
  ext x; simp [eq_comm]

theorem isGaussTuple_gaussVariable (D : PushedPointData X L) : IsGaussTuple (normValuation Ω) K.val ![D.Y.u] ![D.Y.ru] :=
  isGaussTuple_mono ((le_of_pushedPointData D).trans (le_sup_left.trans le_sup_left)) D.hu

open Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues in
theorem transcendental_gaussVariable (D : PushedPointData X L) : Transcendental K D.Y.u :=
  transcendental_of_isGaussVariable (isGaussVariable_of_isGaussTuple (isGaussTuple_gaussVariable D) (gaussVariable_ne_zero D))

open Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues in
theorem transcendental_gaussVariable_and_rationalRank_eq [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (_hB : IsLargeHahnField k Ω) (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) :
    Transcendental K D.Y.u ∧ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple K ![D.Y.u])) = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1 := by
  refine ⟨transcendental_gaussVariable D, ?_⟩
  have hL := isSmallFiniteTypeOverGround_adjoinTuple hK.1 ![D.Y.u]
  have hG := isGaussVariable_of_isGaussTuple (isGaussTuple_gaussVariable D) (gaussVariable_ne_zero D)
  rw [adjoinTuple_single_eq_sup_adjoin] at hL ⊢
  set a' := D.Y.u
  have ha : a' ≠ 0 := hG.1
  have hKL : K ≤ K ⊔ k⟮a'⟯ := le_sup_left
  have haL : a' ∈ K ⊔ k⟮a'⟯ := (le_sup_right : k⟮a'⟯ ≤ _) (mem_adjoin_simple_self k a')
  have h1 : ∀ m : ℕ, 0 < m → ∀ h ∈ K, normValuation Ω a' ^ m ≠ normValuation Ω h := fun m hm f hf e => by
    have hun : normValuation Ω a' = D.Y.ru := by ext; simpa using norm_gaussVariable D
    exact D.Y.indep m hm f hf (by rw [← hun]; exact e)
  obtain ⟨x0, hx0, hx0i⟩ := exists_multiplicativelyIndependentValues_norm_lt_one hK.1
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hyL, hy⟩ := exists_multiplicativelyIndependentValues_norm_lt_one hL
    refine card_le_of_logValue_mem_span (Fin.cons a' x0) hy fun j => ?_
    obtain ⟨h, hK', h0, n, hv⟩ := exists_valuation_eq_mul_zpow_of_mem_sup hG (hyL j).1 (hy.1 j)
    rw [logValue_eq_add_mul_of_valuation_eq h0 ha hv]
    refine add_mem (Submodule.span_mono ?_ (logValue_mem_span_of_multiplicativelyIndependentValues hK.1 rfl (fun i => (hx0 i).1) hx0i hK' h0)) ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp⟩
    · have hmem : logValue (normValuation Ω) a' ∈ Submodule.span ℚ
          (Set.range fun i => logValue (normValuation Ω) ((Fin.cons a' x0 : Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1) → Ω) i)) :=
        Submodule.subset_span ⟨0, by simp⟩
      rw [← zsmul_eq_mul]; exact zsmul_mem hmem n
  · exact le_rationalRank_of_multiplicativelyIndependentValues hL (x := Fin.cons a' x0)
      (fun i => Fin.cases (by simpa using haL) (fun j => by simpa using hKL (hx0 j).1) i)
      (multiplicativelyIndependentValues_cons ha (fun i => (hx0 i).1) hx0i h1)

theorem trdeg_adjoinOverGround_embedding_fieldRange (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) [Desingularization.LogResolution.IsPerfectPrimeField k] :
    Algebra.trdeg (movedGround κg D.Y.Q) (adjoinOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange) = Algebra.trdeg κg (adjoinOverGround κg K) + 1 := by
  rw [trdeg_adjoinOverGround_movedGround (isSmallFiniteTypeOverGround_adjoinTuple hK.1 ![D.Y.u]) D.Y.Q, adjoinTuple_single_eq_sup_adjoin]
  exact trdeg_adjoinOverGround_sup_transcendental hK.1 (transcendental_gaussVariable D)

theorem isValuedFunctionFieldOverGround_embedding_fieldRange [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) :
    IsValuedFunctionFieldOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange :=
  ⟨isSmallFiniteTypeOverGround_embedding_fieldRange D hK.1, D.Y.u, gaussVariable_mem_embedding_fieldRange D, gaussVariable_ne_zero D, by rw [norm_gaussVariable D]; exact_mod_cast D.Y.ru_lt⟩

end PushedPoint
end Desingularization.LogResolution.PushedBall
