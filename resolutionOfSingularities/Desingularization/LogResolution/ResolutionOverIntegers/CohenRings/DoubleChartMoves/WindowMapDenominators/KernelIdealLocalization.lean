import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.TubeMembershipOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace UntiltPointOfRingHom
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.mem_comapBase {S : Subalgebra k K'} {x : K} : x ∈ comapBase (K := K) S ↔ algebraMap K K' x ∈ S := by
  unfold comapBase; rw [Subalgebra.mem_comap]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.isUnitIn_comapBase_iff {S : Subalgebra k K'} {x : K} : IsUnitIn (comapBase (K := K) S) x ↔ IsUnitIn S (algebraMap K K' x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mem_comapBase.1 h1, fun h => h2 ((map_eq_zero_iff _ (algebraMap K K').injective).1 h), ?_⟩
    rw [← map_inv₀]; exact mem_comapBase.1 h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mem_comapBase.2 h1, fun h => h2 (by rw [h, map_zero]), ?_⟩
    rw [mem_comapBase, map_inv₀]; exact h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.isLocalRing_comapBase (S : Subalgebra k K') [IsLocalRing S] : IsLocalRing (comapBase (K := K) S) := by
  have hnt : Nontrivial (comapBase (K := K) S) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have key : ∀ a : comapBase (K := K) S, IsUnit a ↔
      IsUnit (⟨algebraMap K K' (a : K), mem_comapBase.1 a.2⟩ : S) := by
    intro a
    rw [← isUnitIn_iff_isUnit, ← isUnitIn_iff_isUnit, isUnitIn_comapBase_iff]
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, key] at ha hb ⊢
  have := IsLocalRing.nonunits_add (mem_nonunits_iff.2 ha) (mem_nonunits_iff.2 hb)
  rw [mem_nonunits_iff] at this
  convert this using 2
  apply Subtype.ext
  simp

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.comapMaximalIdeal (S : Subalgebra k K') [IsLocalRing S] (B : Subalgebra k K)
    (hB : ∀ x ∈ B, algebraMap K K' x ∈ S) : Ideal B :=
  Ideal.comap (RingHom.codRestrict ((algebraMap K K').comp (B.val : B →ₐ[k] K).toRingHom) S
    (fun x => hB x x.2)) (IsLocalRing.maximalIdeal S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.comapMaximalIdeal_isPrime (S : Subalgebra k K') [IsLocalRing S] (B : Subalgebra k K)
    (hB : ∀ x ∈ B, algebraMap K K' x ∈ S) : (comapMaximalIdeal S B hB).IsPrime :=
  Ideal.IsPrime.comap _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.mem_comapMaximalIdeal {S : Subalgebra k K'} [IsLocalRing S] {B : Subalgebra k K}
    {hB : ∀ x ∈ B, algebraMap K K' x ∈ S} (b : B) : b ∈ comapMaximalIdeal S B hB ↔ ¬ IsUnitIn S (algebraMap K K' (b : K)) := by
  unfold comapMaximalIdeal
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr (isUnitIn_iff_isUnit (R := S) ⟨_, hB b b.2⟩).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.dominates_comapBase_localizationAt (S : Subalgebra k K') [IsLocalRing S] (B : Subalgebra k K)
    (hB : ∀ x ∈ B, algebraMap K K' x ∈ S) : Dominates (comapBase (K := K) S) (localizationAt B (comapMaximalIdeal S B hB)) := by
  have hq := comapMaximalIdeal_isPrime S B hB
  have hle : localizationAt B (comapMaximalIdeal S B hB) ≤ comapBase (K := K) S := by
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact mem_comapBase.2 (hB x hx)
    · have hu : IsUnitIn S (algebraMap K K' (b : K)) := by
        by_contra h; exact hb ((mem_comapMaximalIdeal b).2 h)
      rw [SetLike.mem_coe, mem_comapBase, map_inv₀]; exact hu.2.2
  refine ⟨hle, fun f ⟨hf, hnU⟩ => ⟨hle hf, fun hU => hnU ?_⟩⟩
  obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt B _ hq f hf
  have hbu : IsUnitIn S (algebraMap K K' (b : K)) := by
    by_contra h; exact hb ((mem_comapMaximalIdeal b).2 h)
  have hau : IsUnitIn S (algebraMap K K' (a : K)) := by
    rw [← e, map_mul]; exact isUnitIn_mul (isUnitIn_comapBase_iff.1 hU) hbu
  have ha : a ∉ comapMaximalIdeal S B hB := fun h => (mem_comapMaximalIdeal a).1 h hau
  have hb0 : (b : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
  refine ⟨hf, hU.2.1, ?_⟩
  have ex : f⁻¹ = (b : K) * (a : K)⁻¹ := by
    rw [← e, mul_inv, mul_comm f⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  rw [ex]
  exact mul_mem (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt B _ ha)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) (A : Subalgebra k K) (ξ : WittVector p O) (θ : A →+* UntiltRing Vp ξ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.kernelIdeal : Ideal A := RingHom.ker θ

variable [IsDomain (UntiltRing Vp ξ)]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.instIsPrimeKernelIdeal : (kernelIdeal Vp A ξ θ).IsPrime := RingHom.ker_isPrime _

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.localizationAtKernel : Subalgebra k K := localizationAt A (kernelIdeal Vp A ξ θ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.isUnit_comp_of_mem_primeCompl_kernelIdeal : ∀ y : (kernelIdeal Vp A ξ θ).primeCompl,
    IsUnit ((algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ)).comp  θ y) := by
  intro y
  have h :  θ y ≠ 0 := fun h => y.2 (RingHom.mem_ker.mpr h)
  exact IsLocalization.map_units (UntiltField Vp _) (⟨_, mem_nonZeroDivisors_of_ne_zero h⟩ : nonZeroDivisors (UntiltRing Vp _))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.liftToUntiltField : localizationAtKernel Vp A ξ θ →+* UntiltField Vp ξ :=
  letI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.algebraLocalizationAt A (kernelIdeal Vp A ξ θ)
  haveI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.isLocalization_localizationAt A (kernelIdeal Vp A ξ θ) inferInstance
  IsLocalization.lift (M := (kernelIdeal Vp A ξ θ).primeCompl) (isUnit_comp_of_mem_primeCompl_kernelIdeal Vp A ξ θ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.liftToUntiltField_coe (x : A) :
    liftToUntiltField Vp A ξ θ ⟨x, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ x.2⟩ = algebraMap _ (UntiltField Vp ξ) (θ x) := by
  let _ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.algebraLocalizationAt A (kernelIdeal Vp A ξ θ)
  have := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.isLocalization_localizationAt A (kernelIdeal Vp A ξ θ) inferInstance
  exact IsLocalization.lift_eq (M := (kernelIdeal Vp A ξ θ).primeCompl) (isUnit_comp_of_mem_primeCompl_kernelIdeal Vp A ξ θ) x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.liftToUntiltField_eq_zero_iff (x : localizationAtKernel Vp A ξ θ) : liftToUntiltField Vp A ξ θ x = 0 ↔ ¬ IsUnitIn (localizationAtKernel Vp A ξ θ) (x : K) := by
  obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A (kernelIdeal Vp A ξ θ) inferInstance x x.2
  have hb0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
  have e' : x * ⟨b, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2⟩ = ⟨a, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2⟩ :=
    Subtype.ext e
  have he := congrArg (liftToUntiltField Vp A ξ θ) e'
  rw [map_mul, liftToUntiltField_coe, liftToUntiltField_coe] at he
  have hgb : algebraMap _ (UntiltField Vp ξ) (θ b) ≠ 0 := by
    have h : θ b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  have key : liftToUntiltField Vp A ξ θ x = 0 ↔ a ∈ kernelIdeal Vp A ξ θ := by
    have h2 : θ a = 0 ↔ algebraMap _ (UntiltField Vp ξ) (θ a) = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective _ _)).symm
    rw [RingHom.mem_ker]
    change _ ↔ θ a = 0
    rw [h2, ← he]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right hgb
  rw [key]
  constructor
  · rintro ha ⟨_, hx0, hxi⟩
    have e1 : x * ⟨(x : K)⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have h3 := congrArg (liftToUntiltField Vp A ξ θ) e1
    rw [map_mul, map_one, key.mpr ha, zero_mul] at h3
    exact zero_ne_one h3
  · intro hU
    by_contra ha
    apply hU
    have ha0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem ha
    have hx : (x : K) = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨x.2, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt _ _ ha)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.untiltPointOfRingHom (hC : UntiltFieldIsValued Vp) (hD : IsDistinguished Vp ξ) {mt : ℕ} (tt : Fin mt → k)
    (hadm : ∀ i, untiltRingNorm Vp ξ (θ (algebraMap k A (tt i))) < 1) : UntiltPoint Vp k K tt :=
  { ξ := ξ, dist := hD, R := localizationAtKernel Vp A ξ θ, η := liftToUntiltField Vp A ξ θ, ker := liftToUntiltField_eq_zero_iff Vp A ξ θ
    adm := fun i => by
      rw [show algebraMap k (localizationAtKernel Vp A ξ θ) (tt i) = ⟨algebraMap k A (tt i), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _
        (algebraMap k A (tt i)).2⟩ from rfl, liftToUntiltField_coe, (hC ξ hD).2.2.2.2.2.1]
      exact hadm i
    bdd := fun c => by
      rw [show algebraMap k (localizationAtKernel Vp A ξ θ) c = ⟨algebraMap k A c, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _
        (algebraMap k A c).2⟩ from rfl, liftToUntiltField_coe, (hC ξ hD).2.2.2.2.2.1]
      exact untiltNorm_le_one Vp _ _ }

end

end UntiltPointOfRingHom

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
