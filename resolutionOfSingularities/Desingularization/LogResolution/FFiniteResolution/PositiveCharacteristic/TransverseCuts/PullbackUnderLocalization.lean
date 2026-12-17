import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.DominationOfLocalSubalgebras
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k : Type u} [Field k]

theorem mem_space_and_one_mem_of_one_mem_pullback (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (A : LocalizedFrame k) {J φ : IdealSheaf k A.K}
    {F' : TorusVarietyWithBoundary k A.K A.j} (hop : F'.X ⊆ normalizedBlowup A.space J) (hJ : IsCoherentIdeal A.space J) (hφ : IsCoherentIdeal A.space φ)
    (hiso : IsIsoOffLocus A φ J) {R : Subalgebra k A.K} (hR : R ∈ F'.X) (h1 : (1 : A.K) ∈ pullback A.space φ R) :
    R ∈ A.space ∧ (1 : A.K) ∈ φ R := by
  obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB (hop hR)
  have h1' := one_mem_of_one_mem_pullback_of_dominates hB hV hI A.F.var hφ hRl hR₁ hd h1
  have heq : R = R₁ :=
    hV.dom_eq (hN.var A.F.var hJ).1 (hop hR) (hiso R₁ hR₁ h1') hRl (dominates_refl R) hd
  subst heq
  exact ⟨hR₁, h1'⟩

theorem one_mem_pullback_of_one_mem (hI : IdealSheafProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K} (hφ : IsCoherentIdeal A.space φ) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (h1 : (1 : A.K) ∈ φ R) : (1 : A.K) ∈ pullback A.space φ R := by
  rw [hI.pull_self A.F.var hφ hR]
  exact h1

theorem boundaryIdeal_eq_of_isLocalization (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} {F' : TorusVarietyWithBoundary k A.K A.j} {c' : PresentationChain F' F'.X}
    (hL : IsLocalization A.F F' A.c c' J) {R : Subalgebra k A.K} (hR : R ∈ F'.X) (hRX : R ∈ A.space) :
    F'.π R = A.F.π R := by
  rw [hL.π_eq R hR, hI.pull_self A.F.var A.F.idl hRX]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties
