import Desingularization.SemistableReduction.SeriesFamilies.CoeffValuationBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeHasseNormsBallSupremaEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_spanIn_of_map_generators (i : K →ₐ[k] K') (y : Subalgebra k K) (x : Subalgebra k K') (G : Set K) (Q : Set K')
    (hy : ∀ a ∈ y, i a ∈ x) (hG : ∀ g ∈ G, i g ∈ Desingularization.LogRegularModels.spanIn x Q) : ∀ f ∈ Desingularization.LogRegularModels.spanIn y G, i f ∈ Desingularization.LogRegularModels.spanIn x Q := by
  intro f hf
  change f ∈ Submodule.span y G at hf
  change i f ∈ Submodule.span x Q
  induction hf using Submodule.span_induction with
  | mem g h => exact hG g h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a g _ hg =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have hm : (⟨i a, hy a a.2⟩ : x) • i g ∈ Submodule.span x Q := Submodule.smul_mem _ _ hg
    rwa [Subalgebra.smul_def, smul_eq_mul] at hm

theorem spanIn_image_spanIn (i : K →ₐ[k] K') (y : Subalgebra k K) (x : Subalgebra k K') (G : Set K)
    (hy : ∀ a ∈ y, i a ∈ x) : Desingularization.LogRegularModels.spanIn x (i '' Desingularization.LogRegularModels.spanIn y G) = Desingularization.LogRegularModels.spanIn x (i '' G) := by
  apply Set.Subset.antisymm
  · intro z hz
    change z ∈ Submodule.span x (i '' Desingularization.LogRegularModels.spanIn y G) at hz
    change z ∈ Submodule.span x (i '' G)
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨f, hf, rfl⟩
    exact map_mem_spanIn_of_map_generators i y x G (i '' G) hy (fun g hg => mem_spanIn_of_mem x ⟨g, hg, rfl⟩) f hf
  · intro z hz
    change z ∈ Submodule.span x (i '' G) at hz
    change z ∈ Submodule.span x (i '' Desingularization.LogRegularModels.spanIn y G)
    refine (Submodule.span_mono ?_) hz
    exact Set.image_mono (fun g hg => mem_spanIn_of_mem y hg)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_taylorMap (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R) (L : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (h1 : IsLogTranslation L 1 τ) : ∀ f ∈ R, HasCoeffsIn R (τ f) := by
  obtain ⟨τ₀, h00, h01, hk⟩ := (hT K π R hR L).1 1
  have heq : τ = τ₀ := (hT K π R hR L).2 τ τ₀ h0 h00 (fun a => by rw [h1.1 a, h01.1 a])
    (fun a => by rw [h1.2.1 a, h01.2.1 a]) (fun a => by rw [h1.2.2 a, h01.2.2 a])
  subst heq
  exact hk (Subalgebra.one_mem _)

theorem exists_taylorMap (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R) (L : Desingularization.LogRegularModels.LogCoordinates R (π R)) :
    ∃ τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K, (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation L 1 τ := by
  obtain ⟨τ₀, h00, h01, -⟩ := (hT K π R hR L).1 1
  exact ⟨τ₀, h00, h01⟩

end
end Desingularization.SemistableReduction.BallFamilies.CubeHasseNormsBallSupremaEq
