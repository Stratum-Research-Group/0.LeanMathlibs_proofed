import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

universe u

namespace BlowupChartVariables

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ}

theorem mem_of_mem_prodAffineSpace {v : Fin l → K'} {R : Subalgebra k K'} (hR : R ∈ prodAffineSpace F₀.X v) (a : Fin l) :
    v a ∈ R := by
  obtain ⟨A, -, -, hRA⟩ := hR
  exact TrivialSeminorm.le_of_mem_spec hRA (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))

theorem var_mem_of_mem_space (X' : FrameOverBase F₀ l K') {R : Subalgebra k K'} (hR : R ∈ X'.F.X) (a : Fin l) : X'.v a ∈ R := by
  obtain ⟨I, -, -, -, hop⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hop.1 hR
  exact hd.1 (mem_of_mem_prodAffineSpace hR₁ a)

theorem var_mem_of_isBlowupModel (X' : FrameOverBase F₀ l K') {W : PointSpace k K'} (hW : X'.F.IsBlowupModel W) {R : Subalgebra k K'} (hR : R ∈ W)
    (a : Fin l) : X'.v a ∈ R := by
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
  exact hd.1 (var_mem_of_mem_space X' hR₀ a)

end BlowupChartVariables

theorem varsAreMonomialOfModel (k : Type u) [CommRing k] : VarsAreMonomialOfModel k := by
  intro K K' _ _ _ _ _ _ F₀ l X' V W hW hVW R hR _ a
  have hv : ∀ i, X'.v i ∈ R := fun i => BlowupChartVariables.var_mem_of_isBlowupModel X' hW (hVW hR) i
  exact ⟨hv a, X'.indep.ne_zero a, TrivialSeminorm.pullback_boundaryIdeal_subset_radicalIn_var X' hv a⟩

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
