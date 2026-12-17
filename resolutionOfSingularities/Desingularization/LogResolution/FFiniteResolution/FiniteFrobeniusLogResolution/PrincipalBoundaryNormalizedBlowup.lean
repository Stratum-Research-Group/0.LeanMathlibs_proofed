import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryVariety
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.SncTransverseResolution
import Mathlib
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularParametersOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealBoundedCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupValuativeSpace
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocallyGeneratedIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

namespace UnitIdealDescent
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact (hB.spec_iff.1 hRA).1

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem eq_spanIn_one_of_one_mem {R : Subalgebra k K} {J : Set K} (hsub : J ⊆ R) (hspan : spanIn R J = J)
    (h1 : (1 : K) ∈ J) : J = spanIn R {1} := by
  ext f
  constructor
  · intro hf
    show f ∈ Submodule.span R ({1} : Set K)
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨f, hsub hf⟩, ?_⟩
    show f * 1 = f
    exact mul_one f
  · intro hf
    rw [← hspan]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 h1) hf

theorem one_mem_of_one_mem_spanIn_of_dominates {R R' : Subalgebra k K} (hB : SubalgebraSpecProperties k) (hR' : BirationalSubalgebras.IsLocalSubalgebra R') (hd : Dominates R' R) {J : Set K}
    (hsub : J ⊆ R) (hspan : spanIn R J = J) (h1 : (1 : K) ∈ spanIn R' J) : (1 : K) ∈ J := by
  by_contra hn
  have hJ : J ⊆ nonUnitsIn R' := by
    intro f hf
    refine hd.2 ⟨hsub hf, fun hu => hn ?_⟩
    rw [← hspan]
    have hm := Submodule.smul_mem (Submodule.span R J) (⟨f⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hf)
    have e : ((⟨f⁻¹, hu.2.2⟩ : R) • f : K) = 1 := by
      show f⁻¹ * f = 1
      exact inv_mul_cancel₀ hu.2.1
    rw [e] at hm
    exact hm
  have h2 : (1 : K) ∈ nonUnitsIn R' := by
    rw [← hB.nonU_add hR']
    exact Submodule.span_mono hJ h1
  exact h2.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩

end UnitIdealDescent

open Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.UnitIdealDescent in
theorem normalizedBlowupPreservesPrincipalBoundary (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : NormalizedBlowupPreservesPrincipalBoundary k := by
  intro K _ _ X π J hX hπ hgood hJ hoff
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k
  have hI := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k
  have hN := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k
  obtain ⟨hNX, hMod, -, -⟩ := hN.var hX hJ
  have hOver : LiesOver (normalizedBlowup X J) X := hMod.1
  have h3 : ∀ R ∈ X, (1 : K) ∈ J R → R ∈ normalizedBlowup X J ∧ pullback X π R = π R ∧
      ∀ R' ∈ normalizedBlowup X J, Dominates R' R → R' = R := by
    intro R hR h1
    have hRn : R ∈ normalizedBlowup X J := by
      rw [hN.of_princ hX hJ hR]
      have hat := hI.at_pt (isOpenIn_self hV hX) hJ hR
      exact ⟨1, eq_spanIn_one_of_one_mem hat.1 hat.2.1 h1⟩
    refine ⟨hRn, hI.pull_self hX hπ hR, fun R' hR' hd => ?_⟩
    exact hV.dom_eq hNX hR' hRn (isLocalSubalgebra_of_mem hB hV hNX hR') ⟨le_rfl, subset_rfl⟩ hd
  have h4 : ∀ R' ∈ normalizedBlowup X J, (1 : K) ∈ pullback X π R' → R' ∈ X ∧ (1 : K) ∈ π R' := by
    intro R' hR' h1
    obtain ⟨R, hR, hd⟩ := hOver R' hR'
    have hl := isLocalSubalgebra_of_mem hB hV hNX hR'
    rw [hI.pull_at hX hR hl hd] at h1
    have hat := hI.at_pt (isOpenIn_self hV hX) hπ hR
    have h1R : (1 : K) ∈ π R := one_mem_of_one_mem_spanIn_of_dominates hB hl hd hat.1 hat.2.1 h1
    have e := (h3 R hR (hoff R hR h1R)).2.2 R' hR' hd
    subst e
    exact ⟨hR, h1R⟩
  refine ⟨?_, ?_, h3, h4, ?_, ?_, ?_⟩
  · intro hpr
    refine ⟨hNX, (hI.pull_idl hX (isOpenIn_self hV hNX) hOver hπ).1, hpr, ?_⟩
    intro R' hR' h1
    obtain ⟨hR'X, h1'⟩ := h4 R' hR' h1
    have e := hI.pull_self hX hπ hR'X
    unfold IsLogRegular
    rw [e]
    exact hgood R' hR'X h1'
  · intro hpr R' hR'
    obtain ⟨R, hR, hd⟩ := hOver R' hR'
    obtain ⟨g, hg⟩ := hpr R hR
    refine ⟨g, ?_⟩
    rw [hI.pull_at hX hR (isLocalSubalgebra_of_mem hB hV hNX hR') hd, hg, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.spanIn_spanIn hd.1]
  · rintro ξ c ⟨hξ, h1, hT⟩
    refine ⟨(h3 ξ hξ (hoff ξ hξ h1)).1, by rw [hI.pull_self hX hπ hξ]; exact h1, ?_⟩
    intro R' hR' hle h1'
    obtain ⟨hR'X, h1R⟩ := h4 R' hR' h1'
    have e := hI.pull_self hX hπ hR'X
    have ht := hT R' hR'X hle h1R
    unfold IsSncTransverseClosure at ht ⊢
    rw [e]
    exact ht
  · intro h ξ hD R' hR' i j hi hj
    obtain ⟨R, hR, hd⟩ := hOver R' hR'
    exact hD R hR i j (hd.1.trans hi) (hd.1.trans hj)
  · intro T hT hex
    exact hI.pull_pull hX hNX hOver hT hex

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
