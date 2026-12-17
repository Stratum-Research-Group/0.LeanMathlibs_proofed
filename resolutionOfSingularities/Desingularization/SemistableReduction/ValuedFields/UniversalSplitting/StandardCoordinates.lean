import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ModifiedCoordinateMap
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates

theorem exists_standardCoordinates {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : taylorExpansion.{u} p) (hPB : transformedBasis k p) : specializationCoord k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y W Z
  obtain ⟨tt, htt, htay, hdec⟩ := hPB K P v η n t s j hj hv hF hs Y
  have : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  refine ⟨chi Z hT, initialAutomorphism_twist Z hT, fun m x hx => ?_⟩
  have hA : HasSubst (CoordinateAlgebra Z) := hasSubst_zero (coordinateMatrix_const Z)
  have hΦ : HasSubst (phi Z) := hasSubst_zero (coordinateChange_const Z)
  have hG : HasSubst (Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates.initialGroup j Z.E.Q) := hasSubst_zero (generatingSeries_const j Z.E.Q)
  have hxe : x = Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) :=
    Subtype.ext (hx.trans (Z.us_eq.1 m).symm)
  have hte : TaylorExtension Z hT (Z.us (Sum.inl m)) = C (Z.κ (Y.T.u m)) + theta Z hT m := by
    rw [theta]
    ring
  have hval : ((Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) : Z.N) : Z.E.Q) = Z.κ (Y.T.u m) :=
    Z.us_eq.1 m
  rw [hxe, coordinateExpansion_mem_ker Z hT, hte, subst_add hA, subst_C, correctionTerm_eq Z hT htt htay hdec m,
    subst_comp_subst_apply hΦ hA, hval, add_sub_cancel_left]
  congr 1
  funext l
  rw [phi, subst_comp_subst_apply hG hA]
  congr 1
  funext o
  rcases o with _ | o
  · simp only [Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates.initialGroup, Option.elim]
    rw [← coe_substAlgHom hA, map_neg, coe_substAlgHom, subst_X hA]
    rfl
  · simp only [Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates.initialGroup, Option.elim]
    rw [subst_X hA]
    rfl

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
