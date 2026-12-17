import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryVariety
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.SncTransverseResolution
import Mathlib
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularParametersOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealBoundedCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupValuativeSpace
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

namespace NormalizedBlowupComposition
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) :
    IsLocalSubalgebra R' ∧ ∃ R ∈ W, Dominates R' R := by
  obtain ⟨R, hR, j, -, -, A, -, hsp, hd⟩ := h
  exact ⟨(hB.spec_iff.mp hsp).1, R, hR, hd⟩

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem le_of_le_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R R₁ R' : Subalgebra k K}
    (hR : R ∈ W) (hR₁ : R₁ ∈ W) (hl : IsLocalSubalgebra R') (hle : R ≤ R') (hd : Dominates R' R₁) : R ≤ R₁ := by
  obtain ⟨R₃, ⟨hR₃, hd₃⟩, -⟩ := hB.centre hl hle
  obtain ⟨hR₃W, hle₃⟩ := (hV.gen hW hR).mp hR₃
  rw [hV.dom_eq hW hR₁ hR₃W hl hd hd₃]
  exact hle₃

theorem one_mem_apply_of_le (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R R₁ : Subalgebra k K} (hR : R ∈ W) (hR₁ : R₁ ∈ W) (hle : R ≤ R₁) (h1 : (1 : K) ∈ J R) :
    (1 : K) ∈ J R₁ := by
  rw [hI.gen hW hJ hR hR₁ hle]
  exact Submodule.subset_span h1

theorem one_mem_span_pow_of_one_mem {R : Subalgebra k K} {T : Set K} (h : (1 : K) ∈ T) (d : ℕ) :
    (1 : K) ∈ ((Submodule.span R T ^ d : Submodule R K) : Set K) := by
  have := Submodule.pow_mem_pow (Submodule.span R T) (Submodule.subset_span (R := R) h) d
  simpa using this

theorem one_mem_spanIn_mul_of_one_mem {R : Subalgebra k K} {T T' : Set K} (h : (1 : K) ∈ T) (h' : (1 : K) ∈ T') :
    (1 : K) ∈ spanIn R {f | ∃ a ∈ T, ∃ b ∈ T', f = a * b} :=
  Submodule.subset_span ⟨1, h, 1, h', (one_mul 1).symm⟩

end NormalizedBlowupComposition

open Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.NormalizedBlowupComposition in
theorem normalizedBlowupCompIsNormalizedBlowup (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : NormalizedBlowupCompIsNormalizedBlowup k := by
  intro K _ _ X π J J' hX hπ hJ hJo hJ' hJ'o
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k
  have hId := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k
  have hNb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k
  have hCG : ClosureExtensionOfIdeal k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.closureExtensionOfIdeal k
  have hBC : NormalizedBlowupCompEqBlowupMul k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupCompEqBlowupMul k
  obtain ⟨d, hd2⟩ := hBC hX hJ hJ'
  obtain ⟨-, hnbl2⟩ := hd2 d le_rfl
  have hvar1 := (hNb.var hX hJ).1
  have hov1 := (hNb.var hX hJ).2.1.1
  have hpull1 := (hId.pull_idl hX (isOpenIn_self hV hvar1) hov1 hJ).1
  have hmul1 := (hId.ops ((hId.ops hpull1 hpull1).2.2.1 d) hJ').1
  refine ⟨extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J'), (hCG hX hvar1 hmul1).1, ?_, hnbl2⟩
  intro R hR h1
  refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
  obtain ⟨hl, R₁, hR₁, hd1⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
  have h1₁ := one_mem_apply_of_le hId hX hπ hR hR₁ (le_of_le_of_dominates hB hV hX hR hR₁ hl hle hd1) h1
  have hp : (1 : K) ∈ pullback X J R' := Submodule.subset_span ⟨R₁, hR₁, hd1, hJo R₁ hR₁ h1₁⟩
  have hpπ : (1 : K) ∈ pullback X π R' := Submodule.subset_span ⟨R₁, hR₁, hd1, h1₁⟩
  exact one_mem_spanIn_mul_of_one_mem (one_mem_span_pow_of_one_mem hp d) (hJ'o R' hR' hpπ)

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
