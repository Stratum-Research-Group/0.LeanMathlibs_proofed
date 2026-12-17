import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization

namespace EmptyAtlas

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isGaussTuple_fin_zero (K : IntermediateField k Ω) : IsGaussTuple w K.val (![] : Fin 0 → Ω) 1 := by
  refine ⟨fun i => i.elim0, fun p d => ?_⟩
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hp : p = MvPolynomial.C (p.coeff 0) := by
    ext m
    rw [Subsingleton.elim m 0, MvPolynomial.coeff_C, if_pos rfl]
  conv_rhs => rw [hp, MvPolynomial.eval₂_C]
  rfl

theorem localizationAtCenter_sup_adjoin_empty {K : IntermediateField k Ω} (C : MonomialChart w K) : localizationSetAtCenter w (C.R ⊔ Algebra.adjoin k (Set.range (![] : Fin 0 → Ω))) = C.R := by
  rw [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq]
  exact congrArg (fun B : Subalgebra k Ω => (B : Set Ω)) (C.localizationAtCenterSubalgebra_localRing)

end EmptyAtlas

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsAtlasOfAllCharts_of_isAlgClosed [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ExistsAtlasOfAllCharts k Ω := by
  intro K hV hE
  have h := Desingularization.SemistableReduction.Charts.TrivialOnBase.existsAtlasAdjoinGaussTuple k Ω (normValuation Ω) K 0 ![] hV hE (EmptyAtlas.isGaussTuple_fin_zero K)
  have hK : K ⊔ adjoin k (Set.range (![] : Fin 0 → Ω)) = K := by simp
  revert h
  generalize K ⊔ adjoin k (Set.range (![] : Fin 0 → Ω)) = L at hK ⊢
  subst hK
  rintro ⟨𝒜, e, hR, hX, hle⟩
  refine ⟨𝒜, e, fun i => ?_, hX, hle⟩
  ext f
  rw [hR i f, EmptyAtlas.localizationAtCenter_sup_adjoin_empty]
  exact Iff.rfl

end Desingularization.SemistableReduction.FormalFlows
