import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitIdealEquivariance
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K']

theorem isAdmissibleIdeal_unitIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K' j) : F.IsAdmissibleIdeal F.X (unitIdeal : IdealSheaf k K') := by
  refine ⟨ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal _, ?_, ?_⟩
  · intro A _ _ _
    refine ⟨{1}, ?_, ?_, fun R _ => (ToricResolution.SimplicialReduction.spanIn_singleton_one R).symm⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact A.one_mem
    · intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      exact ⟨0, F.G.one⟩
  · intro R _ f hf
    refine ⟨ToricResolution.SimplicialReduction.pullback_apply_subset F.var F.idl R hf, 0, ?_⟩
    rw [pow_zero]
    exact Submodule.subset_span (R.one_mem : (1 : K') ∈ (R : Set K'))

theorem isOpenSubspace_normalizedBlowup_unitIdeal (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hi : IdealSheafProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K' j) :
    IsOpenSubspace F.X (normalizedBlowup F.X (unitIdeal : IdealSheaf k K')) := by
  refine ⟨fun R hR => (NormalizedBlowupProperties.mem_normalizedBlowup_iff_isPrincipalAt hb hv hi F.var (ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal _) hR).mpr
    ⟨1, (ToricResolution.SimplicialReduction.spanIn_singleton_one R).symm⟩, fun R hR => ?_⟩
  exact ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset F.var hR

theorem good_pullback_boundaryIdeal (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hg : GradingProperties k) (hv : VarietyProperties k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ}
    (X' : FrameOverBase F₀ l K') : ∀ R ∈ X'.F.X, IsLogRegular (pullback X'.F.X X'.F.π) R := by
  intro R hR
  show Nonempty (LogCoordinates R (pullback X'.F.X X'.F.π R))
  rw [CoherentIdeal.pullback_self_eq hb hg hv X'.F.var X'.F.idl hR]
  exact X'.good R hR
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitIdealEquivariance
