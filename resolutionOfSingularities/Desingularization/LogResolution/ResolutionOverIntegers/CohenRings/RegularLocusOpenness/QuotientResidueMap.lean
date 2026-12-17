import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularLocusCharP
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.IndependenceSpreading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ResolutionOfFrobeniusFiniteResidues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteNoetherNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBasePowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PolynomialPBasisPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisKaehlerDifferential
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.PadicIntResolution
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace OpenRegularLocus

open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

noncomputable def quotientResidueMap (hB : FrobeniusLiftBase Λ p κ red s t φ) (q : Ideal Λ) [q.IsPrime] : Λ ⧸ q →+* κ :=
  Ideal.Quotient.lift q red (fun a ha => by
    have hq : q ≤ maximalIdeal Λ := le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
    rw [← RingHom.mem_ker, hB.red_ker]; exact hq ha)

theorem quotientResidueMap_surjective (hB : FrobeniusLiftBase Λ p κ red s t φ) (q : Ideal Λ) [q.IsPrime] :
    Function.Surjective (quotientResidueMap hB q) := by
  intro y
  obtain ⟨x, rfl⟩ := hB.red_surj y
  exact ⟨Ideal.Quotient.mk q x, rfl⟩

theorem isLocalRing_quotient (q : Ideal Λ) [q.IsPrime] : IsLocalRing (Λ ⧸ q) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective

theorem ker_quotientResidueMap (hB : FrobeniusLiftBase Λ p κ red s t φ) (q : Ideal Λ) [q.IsPrime] :
    letI := isLocalRing_quotient q
    RingHom.ker (quotientResidueMap hB q) = maximalIdeal (Λ ⧸ q) := by
  letI := isLocalRing_quotient q
  have hmax : (RingHom.ker (quotientResidueMap hB q)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (quotientResidueMap_surjective hB q)
  exact IsLocalRing.eq_maximalIdeal hmax

noncomputable def residueFieldQuotientEquiv (hB : FrobeniusLiftBase Λ p κ red s t φ) (q : Ideal Λ) [q.IsPrime] :
    letI := isLocalRing_quotient q
    ResidueField (Λ ⧸ q) ≃+* κ :=
  letI := isLocalRing_quotient q
  (Ideal.quotEquivOfEq (ker_quotientResidueMap hB q).symm).trans (RingHom.quotientKerEquivOfSurjective (quotientResidueMap_surjective hB q))

theorem finite_frobenius_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : (frobenius κ p).Finite :=
  MixedTaylorPresentation.PBasisKaehler.finite_frobenius_of_isPBasisOfRing p _ ((isPBasis_iff_isPBasisOfRing _).1 hB.pbasis)

theorem isAdicComplete_quotient (hB : FrobeniusLiftBase Λ p κ red s t φ) (q : Ideal Λ) [q.IsPrime] :
    letI := isLocalRing_quotient q
    IsAdicComplete (maximalIdeal (Λ ⧸ q)) (Λ ⧸ q) := by
  letI := isLocalRing_quotient q
  have := hB.noeth
  have h := FrobeniusIdealRefinement.isAdicComplete_map_quotient (maximalIdeal Λ) hB.complete q
  rwa [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h

end OpenRegularLocus
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
