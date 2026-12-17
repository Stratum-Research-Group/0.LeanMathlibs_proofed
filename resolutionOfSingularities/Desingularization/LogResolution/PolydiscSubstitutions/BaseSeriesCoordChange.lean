import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.TaylorDifferenceSumVar
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

theorem existsBaseSeriesCoordChange {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : ExistsUniqueTaylorMap.{u} p) (hPB : ExistsNormalFormPBasis k p) : ExistsBaseSeriesCoordChange k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hs Y hs1 he1 hk1 W Z
  obtain ⟨tt, htt, htay, hdec⟩ := hPB K P v G η n t s e' j hj hv hF hs Y hs1 he1 hk1
  have : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  refine ⟨taylorDifferenceAtZero Z hT, isAutFixingOrigin_taylorDifferenceAtZero Z hT, fun m x hx => ?_⟩
  have hA : HasSubst (baseSeriesSumVar Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_baseSeriesSumVar Z)
  have hΦ : HasSubst (flowSeriesSubst Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSubst Z)
  have hG : HasSubst (substNoneNegInr j Z.E.Q) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_substNoneNegInr j Z.E.Q)
  have hxe : x = Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) :=
    Subtype.ext (hx.trans (Z.us_eq.1 m).symm)
  have hte : taylorEmbeddedCoords Z hT (Z.us (Sum.inl m)) = C (Z.κ (Y.T.u m)) + coeffTaylorDifference Z hT m := by
    rw [coeffTaylorDifference]; ring
  have hval : ((Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) : Z.N) : Z.E.Q) = Z.κ (Y.T.u m) :=
    Z.us_eq.1 m
  rw [hxe, taylor_inclusion_coeffSubfield Z hT, hte, subst_add hA, subst_C, coeffTaylorDifference_eq_subst Z hT htt htay hdec m,
    subst_comp_subst_apply hΦ hA, hval, add_sub_cancel_left]
  congr 1
  funext l
  rw [flowSeriesSubst, subst_comp_subst_apply hG hA]
  congr 1
  funext o
  rcases o with _ | o
  · simp only [substNoneNegInr, Option.elim]
    rw [← coe_substAlgHom hA, map_neg, coe_substAlgHom, subst_X hA]
    rfl
  · simp only [substNoneNegInr, Option.elim]
    rw [subst_X hA]
    rfl

end Desingularization.LogResolution.ArtinSchreierFlows
