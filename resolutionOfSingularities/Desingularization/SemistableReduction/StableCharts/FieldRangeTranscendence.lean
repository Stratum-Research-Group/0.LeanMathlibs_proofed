import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FieldRangeRationalRank
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {L : IntermediateField k Ω}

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

theorem adjoinTuple_single (t : Ω) : adjoinTuple K ![t] = K ⊔ k⟮t⟯ := by
  show K ⊔ adjoin k (Set.range ![t]) = K ⊔ adjoin k {t}
  congr 2
  ext x; simp [eq_comm]

theorem isGaussTuple_parameter (D : PushedEmbeddingData X L) : IsGaussTuple (normValuation Ω) K.val ![D.Y.u] ![D.Y.ru] :=
  isGaussTuple_of_le ((base_le D).trans (le_sup_left.trans le_sup_left)) D.hu

theorem transcendental_parameter_and_rationalRank_adjoinTuple [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hB : LargeField k Ω) (D : PushedEmbeddingData X L) (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) :
    Transcendental K D.Y.u ∧ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple K ![D.Y.u])) = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1 := by
  have hw := isTrivialOnBase_of_largeField hB
  have h := Desingularization.SemistableReduction.Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw K D.Y.u hK.1 (isGaussVariable_of_isGaussTuple (isGaussTuple_parameter D) (parameter_ne_zero D))
  refine ⟨h.1, ?_⟩
  rw [adjoinTuple_single]
  refine (h.2.1 fun m hm f hf => ?_).1
  have := D.Y.indep m hm f hf
  intro e; apply this
  have hun : normValuation Ω D.Y.u = D.Y.ru := by ext; simpa using norm_parameter D
  rw [← hun]; exact e

theorem trdeg_fieldRange_embedding [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hB : LargeField k Ω) (D : PushedEmbeddingData X L) (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) :
    Algebra.trdeg k D.Y.Q.fieldRange = Algebra.trdeg k K + 1 := by
  have e := AlgEquiv.ofBijective (toFieldRange D.Y.Q) ⟨toFieldRange_injective D.Y.Q, toFieldRange_surjective D.Y.Q⟩
  rw [← e.trdeg_eq, adjoinTuple_single]
  exact trdeg_sup_adjoin_of_transcendental (transcendental_parameter_and_rationalRank_adjoinTuple hB D hK).1

theorem isRankOneFunctionFieldValuation_fieldRange_embedding (hB : LargeField k Ω) (D : PushedEmbeddingData X L) (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) :
    Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) D.Y.Q.fieldRange) := by
  refine ⟨essFiniteType_fieldRange_embedding D hK.1, fun c hc => isTrivialOnBase_of_largeField hB c hc, ⟨D.Y.u, parameter_mem_fieldRange_embedding D⟩, ?_, ?_⟩
  · show ‖D.Y.u‖₊ ≠ 0
    rw [ne_eq, nnnorm_eq_zero]; exact parameter_ne_zero D
  · show ‖D.Y.u‖₊ ≠ 1
    intro h
    have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h
    simp only [coe_nnnorm, norm_parameter D, NNReal.coe_one] at this
    exact absurd D.Y.ru_lt (by rw [← NNReal.coe_lt_coe, this]; simp)

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
