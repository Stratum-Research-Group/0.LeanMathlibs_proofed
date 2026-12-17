import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.AppendSingleIndependence
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace AdjoinCorank

theorem isRankOneFunctionFieldValuation_sup_adjoin (hB : LargeField k Ω) {L : IntermediateField k Ω} (hL : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) L)) (u₀ : Ω) :
    Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) (L ⊔ k⟮u₀⟯)) := by
  obtain ⟨x, hx0, hx1⟩ := hL.2.2
  refine ⟨Desingularization.SemistableReduction.Charts.HenselizationInvariance.essFiniteType_sup_adjoin hL.1 u₀, fun c hc => ?_,
    ⟨⟨x, (le_sup_left : L ≤ L ⊔ k⟮u₀⟯) x.2⟩, hx0, hx1⟩⟩
  show normValuation Ω (algebraMap (L ⊔ k⟮u₀⟯ : IntermediateField k Ω) Ω (algebraMap k _ c)) = 1
  rw [← IsScalarTower.algebraMap_apply]
  exact normValuation_algebraMap_eq_one_of_largeField hB c hc

theorem rationalRank_add_residueTrdeg_sup_adjoin [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hB : LargeField k Ω) {L : IntermediateField k Ω}
    (hEL : Algebra.EssFiniteType k L) {u₀ : Ω} (hG : IsGaussVariable (normValuation Ω) L u₀) :
    Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (L ⊔ k⟮u₀⟯)) + Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) (L ⊔ k⟮u₀⟯)) =
      Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) L) + Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) L) + 1 := by
  have hRS := Desingularization.SemistableReduction.Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase (normValuation_algebraMap_eq_one_of_largeField hB) L u₀ hEL hG
  by_cases h : ∃ n : ℕ, 0 < n ∧ ∃ g ∈ L, normValuation Ω u₀ ^ n = normValuation Ω g
  · obtain ⟨h1, h2⟩ := hRS.2.2 h
    rw [h1, h2]; omega
  · obtain ⟨h1, h2⟩ := hRS.2.1 fun n hn g hg e => h ⟨n, hn, g, hg, e⟩
    rw [h1, h2]; omega

theorem corank_sup_adjoin_eq {L : IntermediateField k Ω} (hfin : Algebra.trdeg k L < Cardinal.aleph0) {u₀ : Ω}
    (htr : Transcendental L u₀)
    (key : Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (L ⊔ k⟮u₀⟯)) + Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) (L ⊔ k⟮u₀⟯)) =
      Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) L) + Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) L) + 1) :
    corank (L ⊔ k⟮u₀⟯) = corank L := by
  unfold corank
  rw [trdeg_sup_adjoin_of_transcendental htr]
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
  have hc1 : (m : Cardinal) + 1 = ((m + 1 : ℕ) : Cardinal) := by norm_cast
  rw [hm, hc1, Cardinal.toNat_natCast, Cardinal.toNat_natCast, key]
  omega

theorem isAffineModel_sup_adjoin (hB : LargeField k Ω) {L : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel (normValuation Ω) L A)
    {u₀ : Ω} (hu1 : normValuation Ω u₀ ≤ 1) : IsAffineModel (normValuation Ω) (L ⊔ k⟮u₀⟯) (A ⊔ Algebra.adjoin k {u₀}) := by
  have h := hA.sup_adjoin (normValuation_algebraMap_eq_one_of_largeField hB) {u₀} (fun z hz => by rw [Finset.mem_singleton.1 hz]; exact hu1)
  rw [Finset.coe_singleton] at h
  exact h

end AdjoinCorank

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
