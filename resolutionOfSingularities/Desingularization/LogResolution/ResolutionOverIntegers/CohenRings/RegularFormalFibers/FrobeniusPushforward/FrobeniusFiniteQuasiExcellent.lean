import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.PBasisRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusPushoutCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.FrobeniusFiniteQuasiExcellence
open AlgebraicGeometry CategoryTheory IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness TensorProduct Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness
variable {p : ℕ} [hp : Fact p.Prime]

theorem isRegularAlgebra_localCompletion_of_frobenius_finite {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CharP A p]
    (hF : (frobenius A p).Finite) : IsRegularAlgebra A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion A) := by
  refine ⟨inferInstance, fun P _ K _ _ _ _ hK => ?_⟩
  have hN := (completionIsNoetherianComplete A).1
  have : Algebra.EssFiniteType P.ResidueField K := IntermediateField.fg_top_iff.1 hK
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.comp A P.ResidueField K
  have hT : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion A ⊗[A] K) :=
    Algebra.EssFiniteType.isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion A) _
  refine ⟨hT, fun Q hQ => ?_⟩
  have : Nontrivial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion A ⊗[A] K) :=
    ⟨⟨0, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (h ▸ Q.zero_mem))⟩⟩
  have : CharP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion A ⊗[A] K) p := charP_of_ringHom (algebraMap A _)
  have : CharP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion A) p := charP_of_ringHom (algebraMap A _)
  have : CharP K p := charP_of_ringHom (algebraMap A K)
  obtain ⟨⟨e, t, ht⟩, -⟩ := PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p) K (frobenius_finite_of_essFiniteType hF)
  let := Algebra.TensorProduct.rightAlgebra (R := A) (A := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion A) (B := K)
  exact isRegularLocalRing_localization_of_isPBasis (isPBasis_algebraMap_of_isFrobeniusPushout (isFrobeniusPushout_tensorProduct (isFrobeniusPushout_localCompletion hF) K) ht) Q

theorem isQuasiExcellentCommRing_of_frobenius_finite {A : Type u} [CommRing A] [IsNoetherianRing A] [CharP A p] (hF : (frobenius A p).Finite) :
    IsQuasiExcellentCommRing A := by
  refine ⟨inferInstance, fun P _ => ?_, fun B _ _ _ => ?_⟩
  · have : CharP (Localization.AtPrime P) p := charP_of_ringHom (algebraMap A _)
    have : IsNoetherianRing (Localization.AtPrime P) :=
      IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
    exact isRegularAlgebra_localCompletion_of_frobenius_finite (frobenius_finite_of_isLocalization P.primeCompl hF)
  · rcases subsingleton_or_nontrivial B with h | h
    · exact isOpen_discrete _
    · have : CharP B p := charP_of_ringHom (algebraMap A B)
      have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
      exact isOpen_regularLocus_of_frobenius_finite (frobenius_finite_of_finiteType (algebraMap A B) (RingHom.finiteType_algebraMap.2 inferInstance) hF)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

theorem isQuasiExcellentOfFrobeniusFinite : FrobeniusFiniteFiniteType.IsQuasiExcellentOfFrobeniusFinite.{u} := by
  intro p _ A _ _ _ h
  exact KunzTheorem.FrobeniusPushforwardFiniteness.isQuasiExcellentCommRing_of_frobenius_finite h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
