import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.ChartSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.EquivariantBoundaryLogResolution
open AlgebraicGeometry CategoryTheory Opposite
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ProjectiveCoordinateCharts
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ProjectiveCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts

theorem adjoin_range_div_eq_of_ne_zero_mem_range {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n n' : ℕ} (s : Fin (n + 1) → K)
    (e : Fin (n' + 1) → Fin (n + 1)) (he : ∀ i, s i ≠ 0 → ∃ k, e k = i) (a : Fin (n + 1)) :
    Algebra.adjoin k (Set.range fun i => s i / s a) = Algebra.adjoin k (Set.range fun l => s (e l) / s a) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : s i = 0
    · show s i / s a ∈ _
      rw [hi, zero_div]
      exact zero_mem _
    · obtain ⟨l, rfl⟩ := he i hi
      exact Algebra.subset_adjoin ⟨l, rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨l, rfl⟩
    exact Algebra.subset_adjoin ⟨e l, rfl⟩

theorem isQuasiProjectivePointSpaceOfQuasiProjective (Λ : Type u) [CommRing Λ] : IsQuasiProjectivePointSpaceOfQuasiProjective.{u} Λ := by
  intro K _ _ _ S _ M ⟨N, j, hj, hjs⟩ hN
  have hcov := iSup_basicOpen_X_eq_top (Λ) N
  have hmem : ∀ z : projectiveSpaceOfDim (Λ) N, ∃ a, z ∈ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) (MvPolynomial.X a) := by
    intro z
    have : z ∈ (⊤ : (projectiveSpaceOfDim (Λ) N).Opens) := trivial
    rw [← hcov] at this
    exact TopologicalSpace.Opens.mem_iSup.1 this
  obtain ⟨a₀, h₀'⟩ := hmem (j.base (genericPoint S))
  have h₀ : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) (MvPolynomial.X a₀) := h₀'
  let s := coordinateInField M j a₀ h₀
  let T := {i : Fin (N + 1) // s i ≠ 0}
  let _ : Fintype T := Fintype.ofFinite T
  have hT : 0 < Fintype.card T := Fintype.card_pos_iff.2 ⟨⟨a₀, coordinateInField_ne_zero M j a₀ h₀ a₀ h₀⟩⟩
  let e : Fin (Fintype.card T - 1 + 1) ≃ T := (finCongr (by omega)).trans (Fintype.equivFin T).symm
  refine ⟨Fintype.card T - 1, fun l => s (e l), fun l => (e l).2, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, hxa⟩ := hmem (j.base x)
    have ha : s a ≠ 0 := coordinateInField_ne_zero M j a₀ h₀ a (genericPoint_mem (show x ∈ j ⁻¹ᵁ _ from hxa))
    refine Set.mem_iUnion.2 ⟨e.symm ⟨a, ha⟩, ?_⟩
    have h1 := point_mem_spec_chartSubalgebra M j a₀ h₀ hjs x a hxa
    have h2 : chartSubalgebra M j a₀ h₀ a = projectiveChart (fun l => s (e l)) (e.symm ⟨a, ha⟩) := by
      simp only [chartSubalgebra, projectiveChart, Equiv.apply_symm_apply]
      exact adjoin_range_div_eq_of_ne_zero_mem_range s (fun l => (e l).1) (fun i hi => ⟨e.symm ⟨i, hi⟩, by simp⟩) a
    rw [← h2]
    exact h1
  · rintro _ ⟨x, rfl⟩
    refine ⟨chartOfOpen M (affineOpenAround x) (genericPoint_mem (mem_affineOpenAround x)), isNormalAffineChart_chartOfOpen M hN (isAffineOpen_affineOpenAround x) _,
      point_mem_spec_chartOfOpen M (isAffineOpen_affineOpenAround x) x (mem_affineOpenAround x), ?_⟩
    intro R hR
    obtain ⟨y, -, rfl⟩ := exists_mem_eq_point_of_mem_spec M (isAffineOpen_affineOpenAround x) _ R hR
    exact ⟨y, rfl⟩
end ProjectiveCoordinateCharts

theorem isQuasiProjectivePointSpaceOfQuasiProjective (Λ : Type u) [CommRing Λ] : IsQuasiProjectivePointSpaceOfQuasiProjective.{u} Λ := Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.ProjectiveCoordinateCharts.isQuasiProjectivePointSpaceOfQuasiProjective Λ
end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels
