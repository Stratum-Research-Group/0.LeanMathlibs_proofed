import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogRegularPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace LogRegularLocus
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem residueChar_mem_pullback (hMo : ModelProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} (hW : F.IsBlowupModel W)
    {R : Subalgebra k K} (hR : R ∈ W) : (F.p : K) ∈ pullback F.X F.π R := by
  obtain ⟨-, -, ⟨hOv, -⟩, -, -, -⟩ := hMo.var hW
  obtain ⟨R₀, hR₀, hd⟩ := hOv R hR
  exact Submodule.subset_span ⟨R₀, hR₀, hd, F.pπ R₀ hR₀⟩

end LogRegularLocus

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
