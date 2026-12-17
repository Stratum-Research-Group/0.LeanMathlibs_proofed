import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealNormSeparation
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
universe u
variable (k : Type u) [Field k]

theorem idealNormsSeparateTube_of_valuativePointProperties (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hc : ClosureExtensionOfIdeal k) (hm : ModelProperties k) : IdealNormsSeparateTube k := by
  intro K _ _ j F W V w w' hM hV hw hw' hlt hEq
  obtain ⟨hWv, -, hMod, hQ, -, hZ⟩ := hm.var hM
  obtain ⟨x, hx, cx⟩ := hw.2.2
  obtain ⟨x', hx', cx'⟩ := hw'.2.2
  have hVv : IsNormalSeparatedVariety V := hv.openVar K V W hWv hV ⟨x, hx⟩
  have hVV := isOpenIn_self_of_isOpenIn hV
  have hP : IsCoherentIdeal V (pullback F.X F.π) := isCoherentIdeal_of_subset hQ.1 hV.1
  have hOver : LiesOver V F.X := fun R hR => hMod.1 R (hV.1 hR)
  have q : idealNorm V (pullback F.X F.π) w = idealNorm F.X F.π w :=
    hp.norm_pull F.var hVv hOver F.idl ⟨x, hx, cx⟩
  have hPe := hEq _ hP (isCosupportedIn_self hi hVV hP)
  have hlt1 : idealNorm V (pullback F.X F.π) w < 1 := q ▸ hlt
  have hlt2 : idealNorm V (pullback F.X F.π) w' < 1 := hPe ▸ hlt1
  have hRW : ∀ {u : SeminormPoint k K}, u ∈ F.tube V → u.R ∈ W ∧ (1 : K) ∈ pullback F.X F.π u.R :=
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
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
