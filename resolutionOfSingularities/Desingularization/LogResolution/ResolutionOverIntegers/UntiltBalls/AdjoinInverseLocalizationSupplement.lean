import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.LocalizationAwayKernel
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseLocalization
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseLocalizationSupplement
section
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_surjective_localization_away_adjoinInv {S : Type*} [CommRing S] {A : Subalgebra k K} (σ : S →+* A)
    (hσ : Function.Surjective σ) (J : Ideal S) (hJ : RingHom.ker σ = J) (s : S)
    (h0 : ((σ s : A) : K) ≠ 0) :
    ∃ σs : Localization.Away s →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A (σ s : K), Function.Surjective σs ∧
      RingHom.ker σs = J.map (algebraMap S _) ∧
      ∀ x, ((σs (algebraMap S _ x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A (σ s : K)) : K) = ((σ x : A) : K) := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInvAlgebra A (σ s : K)
  have hL : IsLocalization.Away (σ s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A (σ s : K)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalization_away_adjoinInv (σ s).2 h0
  refine ⟨IsLocalization.Away.map (Localization.Away s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A _) σ s, ?_, ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.away_map_surjective σ hσ s
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.ker_away_map_eq σ s J hJ.ge (fun a ha => by
      rw [hJ] at ha; exact J.mul_mem_left s ha)
  · intro x
    rw [IsLocalization.Away.map, IsLocalization.map_eq]
    rfl

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseLocalizationSupplement
