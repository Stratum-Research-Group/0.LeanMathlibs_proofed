import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.QuotientResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.NagataCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SeparablePolynomialAtClosedPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace OpenRegularLocus

open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem charZero_of_natCast_ne_zero (hB : FrobeniusLiftBase Λ p κ red s t φ) (D : Type u) [CommRing D] [IsDomain D] [Algebra Λ D]
    (hp : (p : D) ≠ 0) : CharZero D := by
  rcases CharP.char_is_prime_or_zero D (ringChar D) with hc | hc
  · exfalso
    have h0 : ((ringChar D : ℕ) : D) = 0 := ringChar.Nat.cast_ringChar
    by_cases hcp : ringChar D = p
    · exact hp (hcp ▸ h0)
    · have hk : ((ringChar D : ℕ) : κ) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff κ p]
        intro hdvd
        exact hcp ((Nat.prime_dvd_prime_iff_eq (Fact.out) hc).1 hdvd).symm
      have hu : IsUnit ((ringChar D : ℕ) : Λ) := by
        by_contra hnu
        have hm : ((ringChar D : ℕ) : Λ) ∈ maximalIdeal Λ :=
          (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hnu)
        rw [← hB.red_ker, RingHom.mem_ker, map_natCast] at hm
        exact hk hm
      have := hu.map (algebraMap Λ D)
      rw [map_natCast, h0] at this
      exact not_isUnit_zero this
  · have h := ringChar.charP D
    rw [hc] at h
    exact CharP.charP_to_charZero D

theorem exists_open_subset_regularLocus_of_finiteType (hB : FrobeniusLiftBase Λ p κ red s t φ) (D : Type u) [CommRing D] [IsDomain D] [Algebra Λ D]
    [Algebra.FiniteType Λ D] : ∃ U : Set (PrimeSpectrum D), IsOpen U ∧ U.Nonempty ∧ U ⊆ GeometricallyRegularFibers.regularLocus D := by
  classical
  have := hB.noeth
  set q : Ideal Λ := RingHom.ker (algebraMap Λ D) with hq
  have : q.IsPrime := RingHom.ker_isPrime _
  letI := isLocalRing_quotient q
  let quotientKerLift : Λ ⧸ q →+* D := RingHom.kerLift (algebraMap Λ D)
  have hfinj : Function.Injective quotientKerLift := RingHom.kerLift_injective _
  have hfft : quotientKerLift.FiniteType := by
    have h : (quotientKerLift.comp (Ideal.Quotient.mk q)).FiniteType := by
      have : quotientKerLift.comp (Ideal.Quotient.mk q) = algebraMap Λ D := by ext x; rfl
      rw [this]; exact RingHom.finiteType_algebraMap.2 inferInstance
    exact RingHom.FiniteType.of_comp_finiteType h
  let eR := residueFieldQuotientEquiv hB q
  have : CharP (ResidueField (Λ ⧸ q)) p :=
    charP_of_injective_ringHom (f := eR.symm.toRingHom) eR.symm.injective p
  have hFF : IsFrobeniusFinite p (ResidueField (Λ ⧸ q)) :=
    FrobeniusFiniteFiniteType.PadicFrobeniusFinite.finite_frobenius_of_ringEquiv eR.symm p (finite_frobenius_of_frobeniusLiftBase hB)
  obtain ⟨n, O, _, _, _, hO, φ0, hφ0⟩ := CohenStructureAndGRings.cohenStructureTheorem p (Λ ⧸ q) (isAdicComplete_quotient hB q) hFF
  obtain ⟨h0, hp⟩ := CohenStructureAndGRings.noetherNormalizationComplete p (ResidueField (Λ ⧸ q)) O hO n (Λ ⧸ q) φ0 hφ0
  have hpq : (p : Λ ⧸ q) = 0 ↔ (p : D) = 0 := by
    rw [← map_natCast quotientKerLift, map_eq_zero_iff quotientKerLift hfinj]
  by_cases hpD : (p : D) = 0
  · obtain ⟨k, g, hginj, hgfin⟩ := hp (hpq.2 hpD)
    let eO : κ ≃+* ResidueField O := (hO.res.some.trans eR).symm
    have : CharP (ResidueField O) p := charP_of_injective_ringHom (f := eO.toRingHom) eO.injective p
    have hpbO : IsPBasisOfRing p (fun i => eO (red (s i))) :=
      isPBasisOfRing_of_ringEquiv eO.symm (fun i => eO (red (s i))) (fun i => red (s i))
        (fun i => eO.symm_apply_apply _) ((isPBasis_iff_isPBasisOfRing _).1 hB.pbasis)
    have : CharP (MvPowerSeries (Fin k) (ResidueField O)) p :=
      charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin k) (R := ResidueField O)) p
    have hR : (frobenius (MvPowerSeries (Fin k) (ResidueField O)) p).Finite :=
      MixedTaylorPresentation.PBasisKaehler.finite_frobenius_of_isPBasisOfRing p _ (PBasisPair.isPBasisOfRing_mvPowerSeries (N := k) hpbO)
    have : CharP D p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hpD
    letI : Algebra (MvPowerSeries (Fin k) (ResidueField O)) D := (quotientKerLift.comp g).toAlgebra
    have : Algebra.FiniteType (MvPowerSeries (Fin k) (ResidueField O)) D :=
      hfft.comp hgfin.to_finiteType
    exact exists_open_subset_regularLocus_of_charP p (MvPowerSeries (Fin k) (ResidueField O)) D hR
  · obtain ⟨k, g, hginj, hgfin⟩ := h0 (fun h => hpD (hpq.1 h))
    have : CharZero D := charZero_of_natCast_ne_zero hB D hpD
    have hOκ : IsCohenRing p κ O := ⟨hO.maxl, hO.complete, ⟨hO.res.some.trans eR⟩⟩
    obtain ⟨_, red', s', φ', -, hB'⟩ := existsFrobeniusLiftBasePowerSeries p κ e (fun i => red (s i)) hB.pbasis O hOκ k
    have : IsRegularLocalRing (MvPowerSeries (Fin k) O) := PolydiscFrobeniusLift.CotangentIndependence.isRegularLocalRing_of_frobeniusLiftBase hB'
    have : IsRegularRing (MvPowerSeries (Fin k) O) :=
      AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing _
    have : IsDomain (MvPowerSeries (Fin k) O) := hginj.isDomain g
    letI : Algebra (MvPowerSeries (Fin k) O) D := (quotientKerLift.comp g).toAlgebra
    have : Algebra.FiniteType (MvPowerSeries (Fin k) O) D := hfft.comp hgfin.to_finiteType
    exact exists_open_subset_regularLocus_of_charZero (MvPowerSeries (Fin k) O) D (hfinj.comp hginj)

end OpenRegularLocus

theorem regularLocusOpenOfBase (p : ℕ) [Fact p.Prime] : PolydiscFrobeniusLift.RegularLocusOpenOfBase.{u} p := by
  intro Λ κ _ _ _ _ red e m s t φ hB B _ _ _
  have := hB.noeth
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing Λ B
  apply GeometricallyRegularFibers.nagataCriterionOpenRegularLocus B
  intro P _
  have : Algebra.FiniteType Λ (B ⧸ P) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact OpenRegularLocus.exists_open_subset_regularLocus_of_finiteType hB (B ⧸ P)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
