import Desingularization.SemistableReduction.PolydiscInvariance.PushedValuationFamilies
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

theorem pushedGaussPointExists_of_weightedBoundProperties (k : Type u) [Field k] (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (hBase : SubalgebraSpectrumProperties k) : PushedGaussPointExists k :=
  FamiliesPreservePushedValuation.pushedGaussPointExists k hWeightedBoundProperties hA hB hBase

theorem familiesPreservePushedValuation_of_weightedBoundProperties (k : Type u) [Field k] (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) : FamiliesPreservePushedValuation k :=
  FamiliesPreservePushedValuation.familiesPreservePushedValuation k hWeightedBoundProperties hA hB

end Desingularization.SemistableReduction.CubeTranslations
