import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.NormalizedBlowupHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousPullbackSpan
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem hasWeight_of_mem_piece_snoc [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
    {F' : EquivariantBoundaryVariety k K' (j + 1)} (hTO : IsRadiusTorsorFrame F V' Nn Dd r T F') (d : Fin j → ℤ) (l : ℤ) (x : K')
    (hx : x ∈ F'.G.pc (Fin.snoc d l)) : HasWeight (K' := K) T l x := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.grading_piece_eq_of_isTorsorOf hTO] at hx
  obtain ⟨y, -, rfl⟩ := (CubeExtension.mem_extendedGradingPiece F.G T).1 hx
  refine ⟨y, ?_⟩
  simp only [Fin.snoc_last]; ring

variable {j : ℕ} {G : TorusGrading k K' (j + 1)} {T : K'}

theorem hasWeight_last_of_mem_piece (hpc : ∀ d l x, x ∈ G.pc (Fin.snoc d l) → HasWeight (K' := K) T l x) {a : Fin (j + 1) → ℤ} {x : K'}
    (hx : x ∈ G.pc a) : HasWeight (K' := K) T (a (Fin.last j)) x := by
  rw [← Fin.snoc_init_self a] at hx
  exact hpc _ _ _ hx

theorem exists_eq_algebraMap_of_mem_piece_zero (hpc : ∀ d l x, x ∈ G.pc (Fin.snoc d l) → HasWeight (K' := K) T l x) {x : K'} (hx : x ∈ G.pc 0) :
    ∃ h : K, x = algebraMap K K' h := by
  obtain ⟨h, hh⟩ := hasWeight_last_of_mem_piece hpc hx
  exact ⟨h, by simpa using hh⟩

theorem isWeightInvariant_of_isHomogeneous (hpc : ∀ d l x, x ∈ G.pc (Fin.snoc d l) → HasWeight (K' := K) T l x) {A : Subalgebra k K'}
    (hA : G.IsHomogeneous A) : IsWeightInvariant (K' := K) T A := by
  intro f hf
  have h1 : f ∈ ⨆ a, G.pc a ⊓ Subalgebra.toSubmodule A := hA hf
  rw [Submodule.iSup_eq_span] at h1
  refine Submodule.span_mono ?_ h1
  intro g hg
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hg
  exact ⟨ha.2, _, hasWeight_last_of_mem_piece hpc ha.1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousPullbackSpan
