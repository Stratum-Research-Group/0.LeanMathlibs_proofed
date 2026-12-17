import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.TaylorCoordinatesWithLast
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates

theorem toDiscCoordinates_of_initialCoordsPBasis {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : ExistsUniqueTaylorMap.{u} p) (hPB : InitialCoordsPBasis k p) : ToDiscCoordinates k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y W Z
  obtain ⟨tt, htt, htay, hdec⟩ := hPB K P v η n t s j hj hv hF hs Y
  have : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  refine ⟨coeffTaylorDiffAtLastZero Z hT, isAutFixingOrigin_coeffTaylorDiffAtLastZero Z hT, fun m x hx => ?_⟩
  have hA : HasSubst (embeddedCoordsWithLast Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_embeddedCoordsWithLast Z)
  have hΦ : HasSubst (seriesFlowAtNegLast Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_seriesFlowAtNegLast Z)
  have hG : HasSubst (negLastVariableSubst j Z.E.Q) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_negLastVariableSubst j Z.E.Q)
  have hxe : x = Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) :=
    Subtype.ext (hx.trans (Z.us_eq.1 m).symm)
  have hte : taylorEmbeddedBase Z hT (Z.us (Sum.inl m)) = C (Z.κ (Y.T.u m)) + embeddedTaylorCoeffCoordsSubConst Z hT m := by
    rw [embeddedTaylorCoeffCoordsSubConst]
    ring
  have hval : ((Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) : Z.N) : Z.E.Q) = Z.κ (Y.T.u m) :=
    Z.us_eq.1 m
  rw [hxe, taylor_baseField_eq_subst Z hT, hte, subst_add hA, subst_C, embeddedTaylorCoeffCoordsSubConst_eq_subst Z hT htt htay hdec m,
    subst_comp_subst_apply hΦ hA, hval, add_sub_cancel_left]
  congr 1
  funext l
  rw [seriesFlowAtNegLast, subst_comp_subst_apply hG hA]
  congr 1
  funext o
  rcases o with _ | o
  · simp only [negLastVariableSubst, Option.elim]
    rw [← coe_substAlgHom hA, map_neg, coe_substAlgHom, subst_X hA]
    rfl
  · simp only [negLastVariableSubst, Option.elim]
    rw [subst_X hA]
    rfl

end Desingularization.SemistableReduction.ArtinSchreierDiscs
