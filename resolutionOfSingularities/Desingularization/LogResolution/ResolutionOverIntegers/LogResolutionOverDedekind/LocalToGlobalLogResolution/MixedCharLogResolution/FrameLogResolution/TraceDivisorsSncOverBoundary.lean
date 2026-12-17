import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentRestrictionSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CoordinatePrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceDivisorsSncCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CoordinatePrimes IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem boundarySubsetRadicalProd : TraceSnc.BoundarySubsetRadicalProd.{u} p := by
  intro K _ _ _ h _ d hZ hSX hgen
  classical
  obtain ⟨bn, hbi, uB, hu, hg⟩ := boundaryGenerator_eq_unit_mul_prod_pow d
  set xS : Fin d.C.r → d.residuePoint := fun l => d.residueRingHom (boundaryCoord d l) with hxS
  have hprime : ∀ l ∈ Finset.univ.erase d.i, Prime (xS l) := by
    intro l hl
    have h0 : xS l ≠ 0 := fun h0 =>
      d.residueBoundaryEquation_ne_zero (Finset.ne_of_mem_erase hl) (congrArg Subtype.val h0)
    exact (Ideal.span_singleton_prime h0).1 (d.residueBoundaryIdeal_isPrime l)
  have hnd : ∀ l ∈ Finset.univ.erase d.i, ∀ m ∈ Finset.univ.erase d.i,
      l ≠ m → ¬ xS l ∣ xS m := by
    intro l _ m hm hlm hdvd
    have hc : boundaryCoord d m ∈ coordinatePrime d l := Ideal.mem_span_singleton.2 hdvd
    exact boundaryCoord_notMem_coordinatePrime d (Finset.ne_of_mem_erase hm) (Ne.symm hlm) hc
  have key : ∀ b : d.residuePoint, (b : h.KH) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (traceDivisors h.F h.D h.O h.ρ) d.residuePoint →
      ∏ l ∈ Finset.univ.erase d.i, xS l ∣ d.residueRingHom ⟨d.g, d.boundaryGenerator_mem_point⟩ * b := by
    intro b hb
    refine prod_dvd_of_prime_of_forall_dvd _ xS hprime hnd (fun l hl => ?_)
    have hli := Finset.ne_of_mem_erase hl
    by_cases hbl : bn l = 0
    · exact Dvd.dvd.mul_left
        (Ideal.mem_span_singleton.1 (mem_residueEquationIdeal_of_mem_allDivisorsIdeal d hSX hu hg hbi hli hbl hb)) _
    · apply Dvd.dvd.mul_right
      rw [hg, map_mul, map_prod]
      apply Dvd.dvd.mul_left
      have h1 : xS l ∣ d.residueRingHom (boundaryCoord d l ^ bn l) := by
        rw [map_pow]
        exact dvd_pow_self _ hbl
      exact h1.trans
        (Finset.dvd_prod_of_mem (fun m => d.residueRingHom (boundaryCoord d m ^ bn m)) (Finset.mem_univ l))
  have hprod : ∏ k, d.residueOtherBoundaryEquation k = ((∏ l ∈ Finset.univ.erase d.i, xS l : d.residuePoint) : h.KH) := by
    rw [prod_erase_eq_prod_equiv d.i d.otherIndexEquiv]
    exact (map_prod (Subalgebra.val d.residuePoint) (fun k => xS (d.otherIndexEquiv k)) Finset.univ).symm
  have hsub : {f | ∃ a ∈ pullback h.FH.X h.FH.π d.residuePoint,
      ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (traceDivisors h.F h.D h.O h.ρ) d.residuePoint, f = a * b} ⊆
      (Submodule.span d.residuePoint {∏ k, d.residueOtherBoundaryEquation k} : Set h.KH) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hgen] at ha
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 ha
    obtain ⟨c, hc⟩ := key ⟨b, hb.1⟩ hb
    have e : d.residueBoundaryGenerator * b =
        ((∏ l ∈ Finset.univ.erase d.i, xS l : d.residuePoint) : h.KH) * (c : h.KH) := by
      show ((d.residueRingHom ⟨d.g, d.boundaryGenerator_mem_point⟩ * ⟨b, hb.1⟩ : d.residuePoint) : h.KH) =
        (((∏ l ∈ Finset.univ.erase d.i, xS l) * c : d.residuePoint) : h.KH)
      rw [hc]
    refine mem_spanIn_singleton_iff.2 ⟨r * c, d.residuePoint.mul_mem hr c.2, ?_⟩
    rw [hprod, mul_assoc, e]
    ring
  intro z hz
  have hz' : z ∈ Submodule.span d.residuePoint {∏ k, d.residueOtherBoundaryEquation k} := Submodule.span_le.2 hsub hz
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 (show z ∈ spanIn d.residuePoint {∏ k, d.residueOtherBoundaryEquation k} from hz')
  have hpS : ∏ k, d.residueOtherBoundaryEquation k ∈ d.residuePoint := by
    rw [hprod]
    exact SetLike.coe_mem _
  exact ⟨d.residuePoint.mul_mem hr hpS, 1, by rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨r, hr, rfl⟩⟩

theorem traceDivisorsSncOverBoundary : NormalizedBlowupProperties.TraceDivisorsSncOverBoundary.{u} p := TraceSnc.traceDivisorsSncOverBoundary_of_boundarySubsetRadicalProd (boundarySubsetRadicalProd p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

end
