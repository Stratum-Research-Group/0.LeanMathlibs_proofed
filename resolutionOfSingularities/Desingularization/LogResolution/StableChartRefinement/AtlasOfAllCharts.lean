import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.ValuationCharts.AtlasOfChartsTrivialValuation
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace EmptyAdjunction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isGaussTuple_empty_one (K : IntermediateField k Ω) : IsGaussTuple w K.val (![] : Fin 0 → Ω) 1 := by
  refine ⟨fun i => i.elim0, fun p d => ?_⟩
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hp : p = MvPolynomial.C (p.coeff 0) := by
    ext m
    rw [Subsingleton.elim m 0, MvPolynomial.coeff_C, if_pos rfl]
  conv_rhs => rw [hp, MvPolynomial.eval₂_C]
  rfl

theorem centerLocalization_sup_adjoin_empty_eq_centerRing {K : IntermediateField k Ω} (C : ValuationChart w K) :
    centerLocalization w (C.R ⊔ Algebra.adjoin k (Set.range (![] : Fin 0 → Ω))) = C.R := by
  rw [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq]
  exact congrArg (fun B : Subalgebra k Ω => (B : Set Ω)) (C.centerSubalgebra_centerRing)

end EmptyAdjunction

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsAtlasOfAllCharts_of_normValuation_algebraMap_eq_one [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ExistsAtlasOfAllCharts k Ω := by
  intro κg K hV hE hF
  have h := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.existsAtlasOfCharts k Ω (normValuation Ω) K 0 ![] hV.1.1 hE hF (EmptyAdjunction.isGaussTuple_empty_one K)
  have hK : K ⊔ adjoin k (Set.range (![] : Fin 0 → Ω)) = K := by simp
  revert h
  generalize K ⊔ adjoin k (Set.range (![] : Fin 0 → Ω)) = L at hK ⊢
  subst hK
  rintro ⟨𝒜, e, hR, hX, hle, hgr⟩
  refine ⟨𝒜, e, SetLike.ext hgr, fun i => ?_, hX, hle⟩
  ext f
  rw [hR i f, EmptyAdjunction.centerLocalization_sup_adjoin_empty_eq_centerRing]
  exact Iff.rfl

end Desingularization.LogResolution.PushedBall
