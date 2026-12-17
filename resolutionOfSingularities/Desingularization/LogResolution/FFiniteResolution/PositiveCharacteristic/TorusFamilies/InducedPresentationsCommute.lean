import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SeriesCommute
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace InducedPresentationsCommute
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem expansion_map_eq_mapCoeffs (i : K →ₐ[k] K') (p : LocalPresentation k K) (τ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin p.N) K')
    (hτ : ∀ f : (⊤ : Subalgebra k K), ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) d)
      (p.τ f) ∈ (⊤ : Subalgebra k K),
      coeff d (τ ((i.comp (Subalgebra.val ⊤)) f)) = (i.comp (Subalgebra.val ⊤)) ⟨_, hf⟩) :
    ∀ x, τ (i x) = mapCoeffs i (p.τ x) := by
  intro x
  ext d
  obtain ⟨_, hd⟩ := hτ ⟨x, trivial⟩ d
  rw [coeff_mapCoeffs]
  simpa using hd

end InducedPresentationsCommute

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem inducedPresentationsCommute (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : InducedPresentationsCommute k := by
  intro K K' _ _ _ _ i ι _ v N R R' p q p' q' hQ hR hC hp hq
  rcases p' with ⟨Np, τp, _, _, _, _⟩
  rcases q' with ⟨Nq, τq, _, _, _, _⟩
  obtain ⟨⟨hpN, -, -, hpτ⟩, hpv⟩ := hp
  obtain ⟨⟨hqN, -, -, hqτ⟩, hqv⟩ := hq
  dsimp only at hpN hqN hpτ hqτ hpv hqv
  subst hpN
  subst hqN
  exact InducedPresentationsCommute.seriesCommute_of_map hA hB i v hQ.2.2 R R' hR p.τ q.τ τp τq (InducedPresentationsCommute.expansion_map_eq_mapCoeffs i p τp hpτ)
    (InducedPresentationsCommute.expansion_map_eq_mapCoeffs i q τq hqτ) hpv hqv hC

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
