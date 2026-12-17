import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.KrullDimAdjoinRoot
import Desingularization.SemistableReduction.StableCharts.ResidueIndependenceAndRegularParameters
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts

theorem regularAtCenterOfStandardEtale_of_isTrivialOnBase {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.ImmediateExtensions.IsTrivialOnBase k Ω w) : ExistsRegularParametersOfStandardEtaleAdjoin k Ω w := by
  intro K r c s x y W θ G hAff hind hGm hroot hder hx _hy
  set u : Fin c ⊕ Fin s → Ω := Sum.elim y W with hudef
  have hD1 : ∀ f ∈ Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))), w f ≤ 1 := hAff.2.1
  have hSD : Algebra.adjoin k (Set.range u) ≤ Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))) :=
    (adjoin_range_le_adjoin_range_sumElim x u).trans (adjoin_range_le_adjoin_insert x u θ)
  have hS : ∀ f ∈ Algebra.adjoin k (Set.range u), w f ≤ 1 := fun f hf => hD1 f (hSD hf)
  have hui : AlgebraicIndependent k u := hind.comp Sum.inr Sum.inr_injective
  obtain ⟨d, z, hzm, hzI, hd⟩ := exists_maximalIdeal_generators_card_eq_height u hui hS
  have hmax := memIdealSpan_sumElim_adjoin_insert_root_of_lt_one hw x u θ G hD1 hGm hroot hder hx z hzm hzI
  have hdim := ringKrullDim_centerSubalgebra_adjoin_insert_eq x u θ G hAff.1 hD1 hind hGm hroot hx hS z hzm hd hmax
  exact ⟨d, z, fun j => ⟨localizationAtCenterSubalgebra_mono hSD (hzm j).1, (hzm j).2⟩, hmax, hdim⟩

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
