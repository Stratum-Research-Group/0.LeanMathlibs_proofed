import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.EtaleLocalStructure
namespace Desingularization.SemistableReduction.CubeTranslations

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem carriedDeformationsSeparablyAlgebraic (hB : SubalgebraSpectrumProperties k) : CarriedDeformationsSeparablyAlgebraic k where
  car := by
    intro K _ _ σ τ R S _ hS hM hC
    exact CarriedDeformationsSeparablyAlgebraic.isSeparableAlgebraic_of_inHenselization τ hS hM hC
  word := by
    intro K _ _ l h
    exact CarriedDeformationsSeparablyAlgebraic.isSeparableAlgebraic_composeList l h
  car_mono := by
    intro K _ _ σ τ R R' S hD hC
    exact CarriedDeformationsSeparablyAlgebraic.inHenselization_of_dominates τ hD hC
  car_ext := by
    intro K _ _ K' _ _ σ ι i v τ τ' R S R' hE hR' hD hv hC
    exact CarriedDeformationsSeparablyAlgebraic.inHenselization_adjoin_of_extendsFixing i v τ τ' hR' hE hD hv hC
  ofAlg := by
    intro K _ _ p A R _ hp hR hT
    exact CarriedDeformationsSeparablyAlgebraic.exists_inHenselization_of_isAlgebraicOn hB CarriedDeformationsSeparablyAlgebraic.StandardEtale.etaleLocallyGeneratedBySimpleRoot p A R hp hR hT

end Desingularization.SemistableReduction.CubeTranslations
