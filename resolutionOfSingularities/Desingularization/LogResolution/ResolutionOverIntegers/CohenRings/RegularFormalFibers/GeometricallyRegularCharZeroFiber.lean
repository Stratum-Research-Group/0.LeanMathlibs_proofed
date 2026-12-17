import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GeometricRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularityDescent
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

theorem geometricallyRegularOfRegularFiberCharZero : GeometricallyRegularOfRegularFiberCharZero.{u} := by
  intro A B _ _ _ _ P _ hP0 hreg K _ _ _ _ hfg
  have : Algebra.EssFiniteType A (Localization.AtPrime P) :=
    Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
  have : Algebra.EssFiniteType (Localization.AtPrime P) P.ResidueField :=
    Algebra.EssFiniteType.of_surjective (Algebra.ofId _ _) IsLocalRing.residue_surjective
  have : Algebra.EssFiniteType A P.ResidueField :=
    Algebra.EssFiniteType.comp A (Localization.AtPrime P) _
  have : IsNoetherianRing (B ⊗[A] P.ResidueField) := Algebra.EssFiniteType.isNoetherianRing B _
  have hF0 : IsRegularRing (B ⊗[A] P.ResidueField) := isRegularRing_iff.2 (fun Q _ => hreg Q)
  have hF : IsRegularRing (P.ResidueField ⊗[A] B) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm A B P.ResidueField).toRingEquiv
  have hG : QuasiExcellentResolution.IsGeometricallyRegular P.ResidueField (P.ResidueField ⊗[A] B) := by
    intro L _ _ _
    have h := CohenStructureAndGRings.GeometricRegularity.regularTensorFiniteSeparable P.ResidueField L _ hF
    exact ⟨inferInstance, fun Q _ => h.isRegularLocalRing_localization Q⟩
  obtain ⟨hN, hL⟩ :=
    CohenStructureAndGRings.isGeometricallyRegularImpliesFinitelyGenerated_of_regularOfFlatLocalHom CohenStructureAndGRings.regularOfFlatLocalHom P.ResidueField _ hG K hfg
  have hR : IsRegularRing ((P.ResidueField ⊗[A] B) ⊗[P.ResidueField] K) :=
    isRegularRing_iff.2 hL
  let e : (P.ResidueField ⊗[A] B) ⊗[P.ResidueField] K ≃+* B ⊗[A] K :=
    ((Algebra.TensorProduct.comm P.ResidueField _ K).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange A P.ResidueField K K B).toRingEquiv).trans
      (Algebra.TensorProduct.comm A K B).toRingEquiv
  have hR' : IsRegularRing (B ⊗[A] K) := IsRegularRing.of_ringEquiv e
  exact ⟨inferInstance, fun Q _ => hR'.isRegularLocalRing_localization Q⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
