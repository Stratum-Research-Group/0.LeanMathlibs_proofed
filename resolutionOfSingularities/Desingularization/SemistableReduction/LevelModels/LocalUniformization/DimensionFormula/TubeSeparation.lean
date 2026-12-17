import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealNormSeparation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubePointsSeparated
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem tubePointsSeparated (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hc : ExtendByClosureProperties vk) (hm : ModelProperties vk) : TubePointsSeparated vk := by
  intro K _ _ j F W V w w' hM hV hw hw' hlt hEq
  obtain ⟨hWv, -, hMod, hQ, -, hZ⟩ := hm.var hM
  obtain ⟨x, hx, cx⟩ := hw.2.2
  obtain ⟨x', hx', cx'⟩ := hw'.2.2
  have hVv : IsSeparatedVariety V := hv.openVar K V W hWv hV ⟨x, hx⟩
  have hVV := isOpenSubspace_self hV
  have hP : IsCoherentIdealSheaf V (pullback F.X F.π) := isCoherentIdealSheaf_of_subset hQ.1 hV.1
  have hOver : IsOver V F.X := fun R hR => hMod.1 R (hV.1 hR)
  have q : idealNorm V (pullback F.X F.π) w = idealNorm F.X F.π w :=
    hp.norm_pull F.var hVv hOver F.idl ⟨x, hx, cx⟩
  have hPe := hEq _ hP (isCosupportedIn_self hi hVV hP)
  have hlt1 : idealNorm V (pullback F.X F.π) w < 1 := q ▸ hlt
  have hlt2 : idealNorm V (pullback F.X F.π) w' < 1 := hPe ▸ hlt1
  have hRW : ∀ {u : SeminormPoint vk K}, u ∈ F.tube V → u.R ∈ W ∧ (1 : K) ∈ pullback F.X F.π u.R :=
    fun hu => (hZ _).2 ⟨hu.1, hu.2.1⟩
  have h1 := le_of_idealNorm_eq_of_isCosupportedIn hi hp hVV hVv hP hx cx hx' cx'
    (ne_top_of_idealNorm_lt_one hp hVv hP hx cx (hRW hw).2 hlt1) hlt1 hEq
  have h2 := le_of_idealNorm_eq_of_isCosupportedIn hi hp hVV hVv hP hx' cx' hx cx
    (ne_top_of_idealNorm_lt_one hp hVv hP hx' cx' (hRW hw').2 hlt2) hlt2
    (fun J hJ hJc => (hEq J hJ hJc).symm)
  obtain rfl := le_antisymm h1 h2
  obtain ⟨A, hA, hxA, hAV⟩ := hV.2 _ hx
  apply hp.ext (A := A)
  · exact hv.chart_mem hWv (hAV.trans hV.1) (hRW hw).1 ((le_of_mem_spec hxA).trans cx.1)
  · exact hv.chart_mem hWv (hAV.trans hV.1) (hRW hw').1 ((le_of_mem_spec hxA).trans cx'.1)
  · intro f hf
    by_cases hf0 : f = 0
    · subst hf0
      rw [toFun_zero cx, toFun_zero cx']
    · exact toFun_eq_of_idealNorm_eq hv hi hp hc hVv hP hA hAV hf hf0 hxA cx cx' hlt1 hPe hEq
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
