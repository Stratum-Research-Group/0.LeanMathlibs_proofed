import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ThetaFromCompatibleRoots
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerDistinguishedElements
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FontaineThetaExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm in
theorem existsPointOfSeminorm_of_hasThetaMapExtendingSeminorm (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hΩ : HasThetaMapExtendingSeminorm p) :
    ExistsPointOfSeminorm V := by
  intro _hAC hF R _ _ w hw hw1 hwp
  refine exists_untiltRing_point_of_finiteType V hN (fun N w hw hw1 hwp => ?_) R w hw hw1 hwp
  rcases (zero_le : (0 : NNReal) ≤ w (p : _)).eq_or_lt with h | h
  · exact exists_isDistinguished_norm_eq_of_apply_p_eq_zero V hN hF N w hw hw1 h.symm
  · exact exists_isDistinguished_norm_eq_of_apply_p_pos_lt_one V hN hF hΩ N w hw hw1 h hwp

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm in
theorem existsPointOfSeminorm_of_hasCompleteExtensionWithCompatibleRoots_of_hasFontaineTheta (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hR : HasCompleteExtensionWithCompatibleRoots p)
    (hT : HasFontaineTheta p) : ExistsPointOfSeminorm V :=
  existsPointOfSeminorm_of_hasThetaMapExtendingSeminorm V hN (omegaTheta_of_omegaRoots_of_fontaineTheta p hR hT)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
