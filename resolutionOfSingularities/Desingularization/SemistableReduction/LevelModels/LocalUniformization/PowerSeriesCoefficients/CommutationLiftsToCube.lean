import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansionsSwap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeFieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace CommutationLiftsToCube
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem expansion_map_eq_mapCoeffs (i : K →ₐ[k] K') (p : LocalPresentation vk K) (τ : K' →ₐ[k] MvPowerSeries (Fin p.N) K')
    (hτ : ∀ f : (⊤ : Subalgebra vk.integer K), ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) d)
      (p.τ f) ∈ (⊤ : Subalgebra vk.integer K),
      coeff d (τ (((i.restrictScalars vk.integer).comp (Subalgebra.val ⊤)) f)) = ((i.restrictScalars vk.integer).comp (Subalgebra.val ⊤)) ⟨_, hf⟩) :
    ∀ x, τ (i x) = mapCoeffs i (p.τ x) := by
  intro x
  ext d
  obtain ⟨_, hd⟩ := hτ ⟨x, trivial⟩ d
  rw [coeff_mapCoeffs]
  simpa using hd

end CommutationLiftsToCube

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem commutationLiftsToCube (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : CommutationLiftsToCube vk := by
  intro K K' _ _ _ _ i ι _ v N R R' p q p' q' hQ hR hC hp hq
  rcases p' with ⟨Np, τp, _, _, _, _⟩
  rcases q' with ⟨Nq, τq, _, _, _, _⟩
  obtain ⟨⟨hpN, -, -, hpτ⟩, hpv⟩ := hp
  obtain ⟨⟨hqN, -, -, hqτ⟩, hqv⟩ := hq
  dsimp only at hpN hqN hpτ hqτ hpv hqv
  subst hpN
  subst hqN
  have key := CommutationLiftsToCube.composeExpansions_swap_eq_subst_mapCoeffs hA hB i v hQ.2.2 R R' hR p.τ q.τ τp τq (CommutationLiftsToCube.expansion_map_eq_mapCoeffs i p τp hpτ)
    (CommutationLiftsToCube.expansion_map_eq_mapCoeffs i q τq hqτ) hpv hqv
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg1, hg2, hg⟩ := hC
    obtain ⟨k1, k2, k3⟩ := key g (fun j => (hg1 j).2) hg2 hg
    refine ⟨fun j => mapCoeffs i (g j), fun j => ⟨?_, k1 j⟩, k2, k3⟩
    obtain ⟨K₀, hK₀, hc⟩ := (hg1 j).1
    obtain ⟨K₀', hK₀', hi, -⟩ := fieldOfDefinitionExtendsToCube vk i ι v N hQ K₀ hK₀
    exact ⟨K₀', hK₀', fun d => by rw [CommutationLiftsToCube.coeff_mapCoeffs]; exact hi _ (hc d)⟩
  · rintro K₀ K₀' hi - ⟨g, hg1, hg2, hg⟩
    obtain ⟨k1, k2, k3⟩ := key g (fun j => (hg1 j).2) hg2 hg
    exact ⟨fun j => mapCoeffs i (g j), fun j => ⟨fun d => by rw [CommutationLiftsToCube.coeff_mapCoeffs]; exact hi _ ((hg1 j).1 d), k1 j⟩, k2, k3⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
