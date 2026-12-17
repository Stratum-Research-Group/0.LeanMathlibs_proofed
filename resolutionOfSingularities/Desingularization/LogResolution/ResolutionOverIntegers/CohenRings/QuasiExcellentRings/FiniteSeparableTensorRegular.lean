import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GeometricRegularityCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
universe u

open TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity

theorem regularTensorFiniteSeparable : RegularTensorFiniteSeparable.{u} := by
  intro F E T _ _ _ _ _ _ _ hT
  suffices h : IsRegularRing (T ⊗[F] E) from
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm F T E).toRingEquiv
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  have : IsNoetherianRing (T ⊗[F] E) := IsNoetherianRing.of_finite T (T ⊗[F] E)
  rw [isRegularRing_iff]
  intro Q _
  let P := Q.comap (algebraMap T (T ⊗[F] E))
  letI : Q.LiesOver P := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver P Q
  have : IsScalarTower T (Localization.AtPrime P) (Localization.AtPrime Q) := inferInstance
  have : Algebra.FormallyUnramified T (Localization.AtPrime Q) := inferInstance
  have : Algebra.FormallyUnramified (Localization.AtPrime P) (Localization.AtPrime Q) :=
    inferInstance
  have hf : (algebraMap T (T ⊗[F] E)).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have : Module.Flat (Localization.AtPrime P) (Localization.AtPrime Q) :=
    RingHom.Flat.localRingHom hf Q P rfl
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have : Algebra.EssFiniteType T (Localization.AtPrime Q) := inferInstance
  have : Algebra.EssFiniteType (Localization.AtPrime P) (Localization.AtPrime Q) :=
    .of_comp T _ _
  have hF := Algebra.FormallyUnramified.isField_quotient_map_maximalIdeal
    (R := Localization.AtPrime P) (S := Localization.AtPrime Q)
  let _ := hF.toField
  exact (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularIffOfFlatRegularClosedFiber (Localization.AtPrime P) (Localization.AtPrime Q) inferInstance).1
    inferInstance

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity
