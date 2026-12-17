import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.FaithfullyFlatRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RationalFunctionFieldTensorRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.FiniteSeparableTensorRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.SeparablyGeneratedExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.QuasiExcellentComparison
universe u

open TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity in
theorem isGeometricallyRegularImpliesFinitelyGenerated_of_tensorAscent (hD : RegularOfFlatLocalHom.{u}) (hM : ExistsFiniteExtensionSeparablyGenerated.{u}) (hT : RegularTensorRationalFunctionField.{u})
    (hE : RegularTensorFiniteSeparable.{u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution.QuasiExcellentComparison.IsGeometricallyRegularImpliesFinitelyGenerated.{u} := by
  intro k R _ _ _ hR K _ _ hfg
  obtain ⟨k', E₀, K', _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨n, ⟨e⟩⟩, _, _⟩ := hM k K hfg
  have hS : IsRegularRing (k' ⊗[k] R) := by
    have h := hR k'
    have := h.1
    exact isRegularRing_iff.2 h.2
  have h0 : IsRegularRing (E₀ ⊗[k'] (k' ⊗[k] R)) := by
    have := hT k' (k' ⊗[k] R) n hS
    exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.congr e AlgEquiv.refl).toRingEquiv
  have h1 : IsRegularRing (K' ⊗[k'] (k' ⊗[k] R)) := by
    have := hE E₀ K' (E₀ ⊗[k'] (k' ⊗[k] R)) h0
    exact IsRegularRing.of_ringEquiv
      (Algebra.TensorProduct.cancelBaseChange k' E₀ K' K' (k' ⊗[k] R)).toRingEquiv
  have h2 : IsRegularRing (K' ⊗[k] R) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.cancelBaseChange k k' K' K' R).toRingEquiv
  have h3 : IsRegularRing ((K ⊗[k] R) ⊗[K] K') :=
    IsRegularRing.of_ringEquiv
      ((Algebra.TensorProduct.cancelBaseChange k K K' K' R).symm.toRingEquiv.trans
        (Algebra.TensorProduct.comm K K' (K ⊗[k] R)).toRingEquiv)
  have h4 : IsRegularRing (K ⊗[k] R) := isRegularRing_of_faithfullyFlat hD _ ((K ⊗[k] R) ⊗[K] K')
  have h5 : IsRegularRing (R ⊗[k] K) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k K R).toRingEquiv
  exact ⟨inferInstance, fun Q _ => h5.isRegularLocalRing_localization Q⟩

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity in
theorem isGeometricallyRegularImpliesFinitelyGenerated_of_separablyGenerated (hD : RegularOfFlatLocalHom.{u}) (hM : ExistsFiniteExtensionSeparablyGenerated.{u}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution.QuasiExcellentComparison.IsGeometricallyRegularImpliesFinitelyGenerated.{u} :=
  isGeometricallyRegularImpliesFinitelyGenerated_of_tensorAscent hD hM regularTensorRationalFunctionField regularTensorFiniteSeparable

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity in
theorem isGeometricallyRegularImpliesFinitelyGenerated_of_regularOfFlatLocalHom (hD : RegularOfFlatLocalHom.{u}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution.QuasiExcellentComparison.IsGeometricallyRegularImpliesFinitelyGenerated.{u} :=
  isGeometricallyRegularImpliesFinitelyGenerated_of_separablyGenerated hD existsFiniteExtensionSeparablyGenerated

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
