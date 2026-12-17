import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingFieldRangeRank
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem isGaussVariable_of_isGaussTuple {F : IntermediateField k Ω} {t : Ω} {ρ : ℝ≥0} (hG : IsGaussTuple (normValuation Ω) F.val ![t] ![ρ]) (ht : t ≠ 0) :
    ValuationChartsAndHenselization.IsGaussVariable (normValuation Ω) F t := by
  classical
  refine ⟨ht, fun G hGK i => ?_⟩
  let q : MvPolynomial (Fin 1) F :=
    ∑ j ∈ G.support, monomial (Finsupp.single 0 j) ⟨G.coeff j, hGK j⟩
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
  have hn : normValuation Ω t = ρ := by
    have := hG.1 0
    simpa using this
  simpa [hn, Fin.prod_univ_one] using h

theorem adjoinParams_singleton (t : Ω) : adjoinParams K ![t] = K ⊔ k⟮t⟯ := by
  show K ⊔ adjoin k (Set.range ![t]) = K ⊔ adjoin k {t}
  congr 2
  ext x
  simp [eq_comm]

theorem isGaussTuple_gaussVariable (D : PushedEmbeddingData X L) : IsGaussTuple (normValuation Ω) K.val ![D.Y.u] ![D.Y.ru] :=
  isGaussTuple_of_le ((le_of_pushedEmbeddingData D).trans (le_sup_left.trans le_sup_left)) D.hu

theorem transcendental_gaussVariable_and_rationalRank_eq [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (D : PushedEmbeddingData X L) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) :
    Transcendental K D.Y.u ∧ rationalRank k (restrictValuation (normValuation Ω) (adjoinParams K ![D.Y.u])) = rationalRank k (restrictValuation (normValuation Ω) K) + 1 := by
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hK.2.1
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hw K D.Y.u hK.1 (isGaussVariable_of_isGaussTuple (isGaussTuple_gaussVariable D) (gaussVariable_ne_zero D))
  refine ⟨h.1, ?_⟩
  rw [adjoinParams_singleton]
  refine (h.2.1 fun m hm f hf => ?_).1
  have hi := D.Y.indep m hm f hf
  intro e
  apply hi
  have hun : normValuation Ω D.Y.u = D.Y.ru := by
    ext
    simpa using norm_gaussVariable D
  rw [← hun]
  exact e

theorem trdeg_embedding_fieldRange_eq_add_one [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (D : PushedEmbeddingData X L) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) :
    Algebra.trdeg k D.Y.Q.fieldRange = Algebra.trdeg k K + 1 := by
  have e := AlgEquiv.ofBijective (fieldRangeRestrict D.Y.Q) ⟨fieldRangeRestrict_injective D.Y.Q, fieldRangeRestrict_surjective D.Y.Q⟩
  rw [← e.trdeg_eq, adjoinParams_singleton]
  exact trdeg_sup_adjoin_of_transcendental (transcendental_gaussVariable_and_rationalRank_eq hB D hK).1

theorem isRankOneValuedFunctionField_embedding_fieldRange (hB : IsLargeExtension k Ω) (D : PushedEmbeddingData X L) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) :
    IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) D.Y.Q.fieldRange) := by
  refine ⟨essFiniteType_embedding_fieldRange D hK.1, hK.2.1, ⟨D.Y.u, gaussVariable_mem_embedding_fieldRange D⟩, ?_, ?_⟩
  · show ‖D.Y.u‖₊ ≠ 0
    rw [ne_eq, nnnorm_eq_zero]
    exact gaussVariable_ne_zero D
  · show ‖D.Y.u‖₊ ≠ 1
    intro h
    have h1 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h
    simp only [coe_nnnorm, norm_gaussVariable D, NNReal.coe_one] at h1
    exact absurd D.Y.ru_lt (by rw [← NNReal.coe_lt_coe, h1]; simp)

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
