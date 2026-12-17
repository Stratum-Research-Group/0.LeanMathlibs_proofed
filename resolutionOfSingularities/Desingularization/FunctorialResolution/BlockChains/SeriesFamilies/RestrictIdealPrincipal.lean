import Desingularization.SemistableReduction.SeriesFamilies.RestrictIdealPrincipal
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.InvariantChartRestriction
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K'] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame.isPrincipalAt_restrictIdeal (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) (hRB : NormalizedClosureProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hξX : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStable φ) (hφP : ∀ R ∈ A.space, IsPrincipalAt φ R) (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) :
    IsPrincipalAt (restrictIdeal A.space ρ φ) R' := by
  obtain ⟨R, hBel, hspec⟩ := id hR'
  have hloc : BirationalAlgebra.IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  obtain ⟨-, -, -, -, hform, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  unfold IsPrincipalAt
  rw [hform φ R' R hloc hBel]
  obtain ⟨g, hg⟩ := hφP R hBel.1
  have hgφ : g ∈ φ R := by
    rw [hg]
    exact Submodule.subset_span rfl
  have hgR : g ∈ R := (hI.at_pt (isOpenIn_self hV A.F.var) hφ.1.1 hBel.1).1 hgφ
  have hgξ : g ∈ ξ := hBel.2.1 hgR
  refine ⟨ρ ⟨g, hgξ⟩, ?_⟩
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨f, hf, rfl⟩
    rw [hg] at hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hf
    have haξ : (a : A.K) ∈ ξ := hBel.2.1 a.2
    have e : f = ⟨a, haξ⟩ * ⟨g, hgξ⟩ := by
      apply Subtype.ext
      rw [← ha]
      simp [Subalgebra.smul_def]
    have hmem : ρ ⟨a, haξ⟩ ∈ R' :=
      hBel.2.2.1 (Subalgebra.mem_map.2 ⟨⟨a, haξ⟩, a.2, rfl⟩)
    rw [e, map_mul]
    have := Submodule.smul_mem (Submodule.span R' {ρ ⟨g, hgξ⟩}) (⟨_, hmem⟩ : R')
      (Submodule.subset_span (Set.mem_singleton _))
    simpa [Subalgebra.smul_def] using this
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨⟨g, hgξ⟩, hgφ, rfl⟩

end Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
