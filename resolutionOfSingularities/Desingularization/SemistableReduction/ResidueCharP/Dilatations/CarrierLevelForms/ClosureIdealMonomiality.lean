import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeMonoidNonzero
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialContraction
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialClosureIdeal

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K]

theorem subset_and_span_eq_of_isCoherentIdealSheaf {L : FunctionFieldForm g K} (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) {W : ModelSpace L.valuation L.FormField} {J : IdealSheaf L.valuation L.FormField}
    (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ W) : J R ⊆ R ∧ span R (J R) = J R := by
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨T, -, hTA, -, hT⟩ := hJ A hA hAW
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  rw [hT R hRA]
  refine ⟨fun x hx => ?_, ?_⟩
  · induction hx using Submodule.span_induction with
    | mem x hx => exact hAR (hTA hx)
    | zero => exact R.zero_mem
    | add a b _ _ ha hb => exact R.add_mem ha hb
    | smul c w _ hw => exact R.mul_mem c.2 hw
  · show ((Submodule.span R ((Submodule.span R T : Submodule R L.FormField) : Set L.FormField) : Submodule R L.FormField) : Set L.FormField) = _
    rw [Submodule.span_eq]; rfl

private theorem mem_span_one_of_mem (L : FunctionFieldForm g K) {S : Subalgebra L.valuation.integer L.FormField} {x : L.FormField} (hx : x ∈ S) :
    x ∈ span S {(1 : L.FormField)} := by
  show x ∈ Submodule.span S {(1 : L.FormField)}
  refine Submodule.mem_span_singleton.mpr ⟨⟨x, hx⟩, ?_⟩
  show x * 1 = x
  exact mul_one x

private theorem one_mem_monomials (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : (1 : L.FormField) ∈ monomials L.uniformizerIdeal S := by
  refine ⟨S.one_mem, one_ne_zero, ?_⟩
  intro x hx
  have hx' : x ∈ Submodule.span S {L.uniformizerForm} := hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx'
  have hm : a • L.uniformizerForm ∈ S := by
    show (a : L.FormField) * L.uniformizerForm ∈ S
    exact S.mul_mem a.2 (S.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer))
  exact ⟨hm, 1, by rw [pow_one]; exact mem_span_one_of_mem L hm⟩

theorem isMonomialAt_of_one_mem (L : FunctionFieldForm g K) {J : IdealSheaf L.valuation L.FormField} {S : Subalgebra L.valuation.integer L.FormField} (hsub : J S ⊆ S)
    (hsp : span S (J S) = J S) (h1 : (1 : L.FormField) ∈ J S) : IsMonomialAt L J S := by
  show J S = span S (J S ∩ monomials L.uniformizerIdeal S)
  apply Set.Subset.antisymm
  · intro x hx
    have h := mem_span_one_of_mem L (hsub hx)
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (show (1 : L.FormField) ∈ J S ∩ monomials L.uniformizerIdeal S from ⟨h1, one_mem_monomials L S⟩)) h
  · intro x hx
    rw [← hsp]
    exact Submodule.span_mono Set.inter_subset_left hx

theorem principal_of_one_mem (L : FunctionFieldForm g K) {J : IdealSheaf L.valuation L.FormField} {R : Subalgebra L.valuation.integer L.FormField} (hsub : J R ⊆ R)
    (hsp : span R (J R) = J R) (h1 : (1 : L.FormField) ∈ J R) : IsPrincipalAt J R := by
  refine ⟨1, Set.Subset.antisymm (fun x hx => mem_span_one_of_mem L (hsub hx)) fun x hx => ?_⟩
  rw [← hsp]
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr h1) hx
end

end Desingularization.SemistableReduction.LevelIdeals.MonomialClosureIdeal
