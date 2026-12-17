import Mathlib
import Desingularization.Statements
import Together.FFinite.Statement
import Desingularization.EquivalentForms.QuasiExcellenceFromCohenRings
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteQuasiExcellent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusPushoutCompletion

universe u

namespace Together.FFinite

open Desingularization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness

theorem isQuasiExcellentRingOfFFinite : IsQuasiExcellentRingOfFFinite.{u} := by
  intro A _ _ p _ _ hF
  exact isQuasiExcellentRing_of_isQuasiExcellentCommRing (isQuasiExcellentCommRing_of_frobenius_finite (p := p) hF)

theorem fFiniteQuotient : FFiniteQuotient.{u} := by
  intro A _ p _ _ hF I hI
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : CharP (A ⧸ I) p := charP_of_ringHom (p := p) (Ideal.Quotient.mk I)
  exact ⟨inferInstance, frobenius_finite_of_finiteType (p := p) (Ideal.Quotient.mk I)
    (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) hF⟩

theorem fFiniteLocalization : FFiniteLocalization.{u} := by
  intro A _ p _ _ hF S B _ _ _ hB
  have : CharP B p := charP_of_ringHom (p := p) (algebraMap A B)
  exact ⟨inferInstance, frobenius_finite_of_isLocalization (p := p) S hF⟩

theorem fFiniteOfFiniteType : FFiniteOfFiniteType.{u} := by
  intro A B _ _ _ _ p _ _ _ hF
  exact frobenius_finite_of_finiteType (p := p) (algebraMap A B)
    (RingHom.finiteType_algebraMap.mpr inferInstance) hF

theorem fFiniteResidueField : FFiniteResidueField.{u} := by
  intro A _ p _ _ hF P _
  obtain ⟨hch, hloc⟩ := fFiniteLocalization A p hF P.primeCompl (Localization.AtPrime P) inferInstance
  exact fFiniteQuotient (Localization.AtPrime P) p hloc (IsLocalRing.maximalIdeal _)
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top

theorem fFiniteFieldExtension : FFiniteFieldExtension.{u} := by
  intro K L _ _ _ p _ _ hF hfg
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : Algebra.EssFiniteType K L := IntermediateField.fg_top_iff.mp hfg
  exact ⟨inferInstance, frobenius_finite_of_essFiniteType (p := p) (A := K) (B := L) hF⟩

theorem fFiniteAdicCompletion : FFiniteAdicCompletion.{u} := by
  intro R _ _ _ p _ _ hF
  have hinj : Function.Injective (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)) :=
    AdicCompletion.of_injective (IsLocalRing.maximalIdeal R) R
  have : Nontrivial (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    ⟨⟨0, 1, fun h => zero_ne_one (hinj ((map_zero _).trans (h.trans (map_one _).symm)))⟩⟩
  let hch : CharP (AdicCompletion (IsLocalRing.maximalIdeal R) R) p :=
    charP_of_ringHom (p := p) (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R))
  have hpo := isFrobeniusPushout_localCompletion (p := p) (A := R) hF
  have hfin : (frobenius (AdicCompletion (IsLocalRing.maximalIdeal R) R) p).Finite :=
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.finite_isStableUnderBaseChange).of_isPushout hpo.flip hF
  exact ⟨hch, hfin, hpo⟩

end Together.FFinite
