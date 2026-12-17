import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BaseChangeJacobian
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem isStandard_baseChange {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hR : ExistsRetraction.{u}) : StandardBaseChange k p := by
  intro K P _ _ _ _ _ v η _ _ _ n t j S E hP
  refine ⟨⟨S.M, S.a, S.pow_mem, S.base_mem, BaseChange.baseChangeMap E.i S.Φ, ?_, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact BaseChange.valuationCondition_map p E.i E.iso (η.comp S.M.val) S.Φ S.vc
  · intro m
    exact BaseChange.mem_variables_map _ _ _ (S.base m)
  · intro h h' hh
    have hEq : h' = h := Subtype.ext hh
    subst hEq
    rfl
  · rintro ⟨y, hy, hJ⟩
    obtain ⟨π, hπ1, hπ2⟩ := hR E.Q (E.i : P →+* E.Q).fieldRange
      (BaseChange.range_subset_sphere _ (fun x => E.iso x) hP.sph)
    refine ⟨fun l => MvPowerSeries.map (E.i : P →+* E.Q) (y l), fun l => ⟨?_, ?_⟩,
      BaseChange.jacobian_baseChange _ (fun x => E.iso x) π hπ1 hπ2 y hJ⟩
    · have hspan := BaseChange.span_map (E.i : P →+* E.Q)
        (fun h : S.M => fiber (j := j) (S.Φ h)) _ (hy l).1
      show _ ∈ Submodule.span E.Q (Set.range fun h : S.M =>
        fiber (j := j) (MvPowerSeries.map (E.i : P →+* E.Q) (S.Φ h)))
      simp only [BaseChange.fiber_map]
      exact hspan
    · intro I
      rw [MvPowerSeries.coeff_map]
      exact (E.iso _).trans_le ((hy l).2 I)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
