import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.HomogeneousComponentPoly
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.WeightedPowIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GradedCompletionEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.HomogeneousExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ResolutionOfFrobeniusFiniteResidues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.FrobeniusTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CohenStructureTheorem
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HomogeneousExpansion

variable (A : Type u) [CommRing A] [IsLocalRing A] (N : ℕ)

noncomputable def constantCoeffResidue : MvPowerSeries (Fin N) A →+* ResidueField A :=
  (IsLocalRing.residue A).comp (MvPowerSeries.constantCoeff (σ := Fin N) (R := A))

theorem constantCoeffResidue_surjective : Function.Surjective (constantCoeffResidue A N) := by
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨MvPowerSeries.C a, by simp [constantCoeffResidue]⟩

theorem ker_constantCoeffResidue : RingHom.ker (constantCoeffResidue A N) = maximalIdeal (MvPowerSeries (Fin N) A) := by
  ext f
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff, constantCoeffResidue, RingHom.comp_apply,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

noncomputable def residueFieldMvPowerSeriesEquiv : ResidueField (MvPowerSeries (Fin N) A) ≃+* ResidueField A :=
  (Ideal.quotEquivOfEq (ker_constantCoeffResidue A N).symm).trans
    (RingHom.quotientKerEquivOfSurjective (constantCoeffResidue_surjective A N))

end HomogeneousExpansion

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteIntegralClosureOfFiniteType in
theorem gradedQuotientFiniteIntegralClosure_of_gradedCompletion (hCD : CompleteDomainFiniteOverNormal.{u}) (hPC : MvPowerSeriesIsAdicComplete.{u})
    (hGD : GradedCompletionIsDomain.{u}) (hDesc : IntegralClosureFiniteOfGradedCompletion.{u}) : GradedQuotientFiniteIntegralClosure.{u} := by
  intro p _ A _ _ _ hA _ hF N S _ _ _ φ hφ hhom
  have hI : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  have : IsDomain (GradedCompletion A N (RingHom.ker φ.toRingHom)) := hGD A N _ hI hhom
  let e := residueFieldMvPowerSeriesEquiv A N
  have : CharP (ResidueField (MvPowerSeries (Fin N) A)) p :=
    charP_of_injective_ringHom (f := (e.symm : ResidueField A →+* _)) e.symm.injective p
  have hF' : IsFrobeniusFinite p (ResidueField (MvPowerSeries (Fin N) A)) := CohenStructureTheorem.isFrobeniusFinite_of_ringEquiv e.symm hF
  obtain ⟨R, _, _, _, _, _, hinj, hfin, hch⟩ := hCD p (MvPowerSeries (Fin N) A) (hPC A hA N) hF'
    (GradedCompletion A N (RingHom.ker φ.toRingHom)) Ideal.Quotient.mk_surjective
  have hR : IsJapanese R := by
    rcases hch with hch | ⟨_, hfr⟩
    · exact isJapanese_of_charZero R
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteIntegralClosureOfFiniteType.isJapaneseOfFrobeniusFinite p R hfr
  have hN2 := isJapanese_of_finite hinj hfin hR
  exact hDesc A N S φ hφ hhom (hN2 _ (fun _ _ h => h) (Module.Finite.self _))

theorem gradedQuotientFiniteIntegralClosure_of_completeDomainFiniteOverNormal (hCD : CompleteDomainFiniteOverNormal.{u}) : GradedQuotientFiniteIntegralClosure.{u} :=
  gradedQuotientFiniteIntegralClosure_of_gradedCompletion hCD mvPowerSeriesIsAdicComplete HomogeneousExpansion.gradedCompletionIsDomain
    (integralClosureFiniteOfGradedCompletion_of_homogeneousFractions integralClosureSpannedByHomogeneousFractions)

theorem gradedQuotientFiniteIntegralClosure : GradedQuotientFiniteIntegralClosure.{u} :=
  gradedQuotientFiniteIntegralClosure_of_completeDomainFiniteOverNormal completeDomainFiniteOverNormal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
