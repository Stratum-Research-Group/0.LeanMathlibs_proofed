import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.SeriesCommuteExtension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

namespace CubeCommutingLifts
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem apply_map_eq_mapCoeffs_expand (i : K →ₐ[k] K') (p : LocalPresentation k K) (τ : K' →ₐ[k] MvPowerSeries (Fin p.N) K')
    (hτ : ∀ f : (⊤ : Subalgebra k K), ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) d)
      (p.τ f) ∈ (⊤ : Subalgebra k K),
      coeff d (τ ((i.comp (Subalgebra.val ⊤)) f)) = (i.comp (Subalgebra.val ⊤)) ⟨_, hf⟩) :
    ∀ x, τ (i x) = mapCoeffs i (p.τ x) := by
  intro x
  ext d
  obtain ⟨_, hd⟩ := hτ ⟨x, trivial⟩ d
  rw [coeff_mapCoeffs]
  simpa using hd

end CubeCommutingLifts

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubeCommutingLifts (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) : CubeCommutingLifts k := by
  intro K K' _ _ _ _ i ι _ v N R R' p q p' q' hQ hR hC hp hq
  rcases p' with ⟨Np, τp, _, _, _, _⟩
  rcases q' with ⟨Nq, τq, _, _, _, _⟩
  obtain ⟨⟨hpN, -, -, hpτ⟩, hpv⟩ := hp
  obtain ⟨⟨hqN, -, -, hqτ⟩, hqv⟩ := hq
  dsimp only at hpN hqN hpτ hqτ hpv hqv
  subst hpN
  subst hqN
  exact CubeCommutingLifts.seriesCommute_extension_of_seriesCommute hA hB i v hQ.2.2 R R' hR p.τ q.τ τp τq (CubeCommutingLifts.apply_map_eq_mapCoeffs_expand i p τp hpτ)
    (CubeCommutingLifts.apply_map_eq_mapCoeffs_expand i q τq hqτ) hpv hqv hC

end Desingularization.SemistableReduction.BallFamilies
