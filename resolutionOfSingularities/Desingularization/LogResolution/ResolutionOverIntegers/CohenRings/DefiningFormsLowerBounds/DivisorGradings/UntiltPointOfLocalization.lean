import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormInf
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (R : Subalgebra Λ K) (e0 : R →+* UntiltRing V ξ) [IsDomain (UntiltRing V ξ)]

noncomputable abbrev kernelIdeal : Ideal R := RingHom.ker e0

instance instIsPrimeKernelIdeal : (kernelIdeal R e0).IsPrime := RingHom.ker_isPrime _

theorem isUnit_algebraMap_comp_of_mem_primeCompl : ∀ y : (kernelIdeal R e0).primeCompl,
    IsUnit ((algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp e0 y) := by
  intro y
  have h : e0 y ≠ 0 := fun h => y.2 (RingHom.mem_ker.mpr h)
  exact IsLocalization.map_units (UntiltField V _) (⟨_, mem_nonZeroDivisors_of_ne_zero h⟩ : nonZeroDivisors (UntiltRing V _))

noncomputable def localizationLift : localizationAt R (kernelIdeal R e0) →+* UntiltField V ξ :=
  letI := algebraLocalizationAt R (kernelIdeal R e0)
  haveI := isLocalization_localizationAt R (kernelIdeal R e0) inferInstance
  IsLocalization.lift (M := (kernelIdeal R e0).primeCompl) (isUnit_algebraMap_comp_of_mem_primeCompl R e0)

theorem localizationLift_coe (x : R) :
    localizationLift R e0 ⟨x, le_localizationAt _ _ x.2⟩ = algebraMap _ (UntiltField V ξ) (e0 x) := by
  let _ := algebraLocalizationAt R (kernelIdeal R e0)
  have := isLocalization_localizationAt R (kernelIdeal R e0) inferInstance
  exact IsLocalization.lift_eq (M := (kernelIdeal R e0).primeCompl) (isUnit_algebraMap_comp_of_mem_primeCompl R e0) x

theorem localizationLift_eq_zero_iff (x : localizationAt R (kernelIdeal R e0)) : localizationLift R e0 x = 0 ↔ ¬ IsUnitIn (localizationAt R (kernelIdeal R e0)) (x : K) := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt R (kernelIdeal R e0) inferInstance x x.2
  have hb0 := coe_ne_zero_of_notMem hb
  have e' : x * ⟨b, le_localizationAt _ _ b.2⟩ = ⟨a, le_localizationAt _ _ a.2⟩ := Subtype.ext e
  have he := congrArg (localizationLift R e0) e'
  rw [map_mul, localizationLift_coe, localizationLift_coe] at he
  have hgb : algebraMap _ (UntiltField V ξ) (e0 b) ≠ 0 := by
    have h : e0 b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  have key : localizationLift R e0 x = 0 ↔ a ∈ kernelIdeal R e0 := by
    have h2 : e0 a = 0 ↔ algebraMap _ (UntiltField V ξ) (e0 a) = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective _ _)).symm
    rw [RingHom.mem_ker, h2, ← he]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right hgb
  rw [key]
  constructor
  · rintro ha ⟨_, hx0, hxi⟩
    have e1 : x * ⟨(x : K)⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have h3 := congrArg (localizationLift R e0) e1
    rw [map_mul, map_one, key.mpr ha, zero_mul] at h3
    exact zero_ne_one h3
  · intro hU
    by_contra ha
    apply hU
    have ha0 := coe_ne_zero_of_notMem ha
    have hx : (x : K) = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨x.2, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le_localizationAt _ _ b.2) (inv_mem_localizationAt _ _ ha)

theorem localizationLift_algebraMap (a : Λ) :
    localizationLift R e0 (algebraMap Λ (localizationAt R (kernelIdeal R e0)) a) = algebraMap _ (UntiltField V ξ) (e0 (algebraMap Λ R a)) :=
  localizationLift_coe R e0 (algebraMap Λ R a)

noncomputable def untiltPointOfLocalization {m : ℕ} (t : Fin m → Λ) (hd : IsDistinguished V ξ)
    (hadm : ∀ i, untiltFieldNorm V ξ (algebraMap _ (UntiltField V ξ) (e0 (algebraMap Λ R (t i)))) < 1)
    (hbdd : ∀ a : Λ, untiltFieldNorm V ξ (algebraMap _ (UntiltField V ξ) (e0 (algebraMap Λ R a))) ≤ 1) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ K t where
  ξ := ξ
  dist := hd
  R := localizationAt R (kernelIdeal R e0)
  η := localizationLift R e0
  ker := localizationLift_eq_zero_iff R e0
  adm := fun i => by rw [localizationLift_algebraMap]; exact hadm i
  bdd := fun a => by rw [localizationLift_algebraMap]; exact hbdd a

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
