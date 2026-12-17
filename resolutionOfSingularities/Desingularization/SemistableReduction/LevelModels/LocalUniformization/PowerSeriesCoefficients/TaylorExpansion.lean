import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoeffValuationOnExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_span_of_mem_span (i : K →ₐ[k] K') (y : Subalgebra vk.integer K) (x : Subalgebra vk.integer K') (G : Set K) (Q : Set K')
    (hy : ∀ a ∈ y, i a ∈ x) (hG : ∀ g ∈ G, i g ∈ span x Q) : ∀ f ∈ span y G, i f ∈ span x Q := by
  intro f hf
  change f ∈ Submodule.span y G at hf
  change i f ∈ Submodule.span x Q
  induction hf using Submodule.span_induction with
  | mem g h => exact hG g h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a g _ hg =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have hmem : (⟨i a, hy a a.2⟩ : x) • i g ∈ Submodule.span x Q := Submodule.smul_mem _ _ hg
    rwa [Subalgebra.smul_def, smul_eq_mul] at hmem

theorem span_image_span (i : K →ₐ[k] K') (y : Subalgebra vk.integer K) (x : Subalgebra vk.integer K') (G : Set K)
    (hy : ∀ a ∈ y, i a ∈ x) : span x (i '' span y G) = span x (i '' G) := by
  apply Set.Subset.antisymm
  · intro z hz
    change z ∈ Submodule.span x (i '' span y G) at hz
    change z ∈ Submodule.span x (i '' G)
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨f, hf, rfl⟩
    exact map_mem_span_of_mem_span i y x G (i '' G) hy (fun g hg => mem_span_of_mem x ⟨g, hg, rfl⟩) f hf
  · intro z hz
    change z ∈ Submodule.span x (i '' G) at hz
    change z ∈ Submodule.span x (i '' span y G)
    refine (Submodule.span_mono ?_) hz
    exact Set.image_mono (fun g hg => mem_span_of_mem y hg)

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem coeffs_mem_of_isTaylor (hT : LogCharts.TaylorMapExistsUnique vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (hR : IsPoint R) (L : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (h1 : IsLogTranslation L 1 τ) : ∀ f ∈ R, HasCoeffsIn R (τ f) := by
  obtain ⟨τ₀, h00, h01, hk⟩ := (hT K π R hR L).1 1
  have heq : τ = τ₀ := (hT K π R hR L).2 τ τ₀ h0 h00 (fun a => by rw [h1.1 a, h01.1 a])
    (fun a => by rw [h1.2.1 a, h01.2.1 a]) (fun a => by rw [h1.2.2 a, h01.2.2 a])
  subst heq
  exact hk (Subalgebra.one_mem _)

theorem exists_taylor_expansion (hT : LogCharts.TaylorMapExistsUnique vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (hR : IsPoint R) (L : LogCoordinates R (π R)) :
    ∃ τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K, (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation L 1 τ := by
  obtain ⟨τ₀, h00, h01, -⟩ := (hT K π R hR L).1 1
  exact ⟨τ₀, h00, h01⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
