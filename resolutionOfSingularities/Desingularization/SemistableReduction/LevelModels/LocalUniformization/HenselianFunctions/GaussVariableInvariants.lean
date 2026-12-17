import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendentalAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace AdjoinTranscendental

theorem isRankOneValuedFunctionField_sup_adjoin (hB : IsLargeExtension k Ω) {L : IntermediateField k Ω} (hL : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) L)) (u₀ : Ω) :
    IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) (L ⊔ k⟮u₀⟯)) := by
  obtain ⟨x, hx0, hx1⟩ := hL.2.2
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.HenselianInvariance.essFiniteType_sup hL.1 u₀, hB.ground, ?_⟩
  exact ⟨⟨x, (le_sup_left : L ≤ L ⊔ k⟮u₀⟯) x.2⟩, hx0, hx1⟩

theorem rationalRank_add_residueTrdeg_sup_of_isGaussVariable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) {L : IntermediateField k Ω}
    (hEL : Algebra.EssFiniteType k L) {u₀ : Ω} (hG : IsGaussVariable (normValuation Ω) L u₀) :
    rationalRank k (restrictValuation (normValuation Ω) (L ⊔ k⟮u₀⟯)) + residueTrdeg k (restrictValuation (normValuation Ω) (L ⊔ k⟮u₀⟯)) =
      rationalRank k (restrictValuation (normValuation Ω) L) + residueTrdeg k (restrictValuation (normValuation Ω) L) + 1 := by
  have hRS := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround (isGround_of_isLargeExtension hB) L u₀ hEL hG
  by_cases h : ∃ n : ℕ, 0 < n ∧ ∃ g ∈ L, normValuation Ω u₀ ^ n = normValuation Ω g
  · obtain ⟨h1, h2⟩ := hRS.2.2 h
    rw [h1, h2]
    omega
  · obtain ⟨h1, h2⟩ := hRS.2.1 fun n hn g hg e => h ⟨n, hn, g, hg, e⟩
    rw [h1, h2]
    omega

theorem corank_sup_adjoin_eq_of_transcendental {L : IntermediateField k Ω} (hfin : Algebra.trdeg k L < Cardinal.aleph0) {u₀ : Ω}
    (htr : Transcendental L u₀)
    (key : rationalRank k (restrictValuation (normValuation Ω) (L ⊔ k⟮u₀⟯)) + residueTrdeg k (restrictValuation (normValuation Ω) (L ⊔ k⟮u₀⟯)) =
      rationalRank k (restrictValuation (normValuation Ω) L) + residueTrdeg k (restrictValuation (normValuation Ω) L) + 1) :
    corank (L ⊔ k⟮u₀⟯) = corank L := by
  unfold corank
  rw [trdeg_sup_adjoin_of_transcendental htr]
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
  have hc1 : (m : Cardinal) + 1 = ((m + 1 : ℕ) : Cardinal) := by norm_cast
  rw [hm, hc1, Cardinal.toNat_natCast, Cardinal.toNat_natCast, key]
  omega

theorem isAffineModel_sup_adjoin_of_le_one (hB : IsLargeExtension k Ω) {L : IntermediateField k Ω} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hA : IsAffineModel (normValuation Ω) L A)
    {u₀ : Ω} (hu1 : normValuation Ω u₀ ≤ 1) : IsAffineModel (normValuation Ω) (L ⊔ k⟮u₀⟯) (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {u₀}) := by
  have h := hA.sup_adjoin {u₀} (fun z hz => by rw [Finset.mem_singleton.1 hz]; exact hu1)
  rw [Finset.coe_singleton] at h
  exact h

end AdjoinTranscendental

end StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
