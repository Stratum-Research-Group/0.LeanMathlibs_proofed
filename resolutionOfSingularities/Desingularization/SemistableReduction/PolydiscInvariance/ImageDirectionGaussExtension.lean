import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.TransportToImage
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem imageDirectionExtendsToGaussExtension : ImageDirectionExtendsToGaussExtension k := by
  intro K K' _ _ _ _ Ω _ _ _ _ s i v P P' L L' h u α α' Ax hP hP' _ hPi hPv hAx hE
  refine ⟨TransportToImage.transportToImage P' L' hP' α', ⟨fun f a => ?_, fun b f hf => ?_⟩,
    fun f z hz n => TransportToImage.coeff_transportToImage P' L' hP' α' f z hz n⟩
  · obtain ⟨g, hg⟩ := (hP f).1 f.2
    have hz : ((IntermediateField.inclusion h f : L') : Ω) = P' (i g) := by
      rw [hPi]
      exact hg.symm
    rw [TransportToImage.coeff_transportToImage P' L' hP' α' (i g) _ hz a, hE.1, hPi]
    exact (hAx g f hg.symm a).symm
  · exact TransportToImage.transportToImage_C P' L' hP' α' (v b) f (by rw [hf, hPv]) (hE.2 b)

end Desingularization.SemistableReduction.CubeTranslations
