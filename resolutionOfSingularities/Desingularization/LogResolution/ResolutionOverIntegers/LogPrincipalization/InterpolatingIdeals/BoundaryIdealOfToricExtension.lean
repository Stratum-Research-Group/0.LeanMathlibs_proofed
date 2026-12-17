import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.EmbeddingFromBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.EmbeddingFromBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
universe u

theorem le_normalization {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) : A ≤ normalization A :=
  fun x hx => Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

theorem comapBase_mapToExtensionField {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] (Rb : Subalgebra k K) : comapBase (K' := K') (mapToExtensionField (K' := K') Rb) = Rb := by
  ext x
  show (IsScalarTower.toAlgHom k K K') x ∈ Rb.map _ ↔ x ∈ Rb
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [← (IsScalarTower.toAlgHom k K K').toRingHom.injective e]
  · intro hx
    exact ⟨x, hx, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.EmbeddingFromBase
