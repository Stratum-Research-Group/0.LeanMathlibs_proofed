import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TowerExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroRootGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace HomogeneousChartUnion

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def homogeneousChartUnion {j : ℕ} (G : TorusGrading Λ K j) (V' : PointSpace Λ K) : PointSpace Λ K :=
  {R | ∃ A : Subalgebra Λ K, ToricExtension.IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ V'}

theorem homogeneousChartUnion_subset {j : ℕ} (G : TorusGrading Λ K j) (V' : PointSpace Λ K) : homogeneousChartUnion G V' ⊆ V' := by
  rintro R ⟨A, -, -, hR, hA⟩
  exact hA hR

theorem isOpenSubspace_homogeneousChartUnion_self {j : ℕ} (G : TorusGrading Λ K j) (V' : PointSpace Λ K) :
    IsOpenSubspace (homogeneousChartUnion G V') (homogeneousChartUnion G V') :=
  ⟨subset_rfl, fun _ ⟨A, hA, hG, hR, hAV⟩ => ⟨A, hA, hR, fun _ hR' => ⟨A, hA, hG, hR', hAV⟩⟩⟩

theorem homogeneousChartUnion_isCoveredByHomogeneousCharts {j : ℕ} (G : TorusGrading Λ K j) (V' : PointSpace Λ K) : G.IsCoveredByHomogeneousCharts (homogeneousChartUnion G V') :=
  fun _ ⟨A, hA, hG, hR, hAV⟩ => ⟨A, hA, hG, hR, fun _ hR' => ⟨A, hA, hG, hR', hAV⟩⟩

theorem isCoherentIdeal_isHomogeneousIdeal_isCosupportedIn_empty {j : ℕ} (G : TorusGrading Λ K j) (J π : IdealSheaf Λ K) :
    IsCoherentIdeal (∅ : PointSpace Λ K) J ∧ G.IsHomogeneousIdeal ∅ J ∧ IsCosupportedIn ∅ J π := by
  refine ⟨fun A _ hA => ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩,
      fun R hR => (hA hR).elim⟩,
    fun A _ _ hA => ⟨∅, Set.empty_subset _, fun f hf => hf.elim, fun R hR => (hA hR).elim⟩,
    fun R hR => hR.elim⟩
  intro x hx
  rw [Set.mem_singleton_iff.1 hx]
  exact A.one_mem

end
end HomogeneousChartUnion

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
