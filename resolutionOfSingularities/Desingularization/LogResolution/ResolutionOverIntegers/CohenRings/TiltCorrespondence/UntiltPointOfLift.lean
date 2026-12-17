import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift (le_localizationAt algebraLocalizationAt isLocalization_localizationAt exists_mul_eq_of_mem_localizationAt coe_ne_zero_of_notMem inv_mem_localizationAt)
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.liftModUntilt (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O) :
    D.S ⧸ Ideal.span {D.C.definingEquation p} →+* UntiltRing V (j (D.C.definingEquation p)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    show Ideal.Quotient.mk _ (j (c * D.C.definingEquation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.inducedQuotientMap_mk (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O) (s : D.S) :
    liftModUntilt V D j (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.residueMap (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O) :
    D.R →+* UntiltRing V (j (D.C.definingEquation p)) := (liftModUntilt V D j).comp D.ι

section
variable (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O)
  [IsDomain (UntiltRing V (j (D.C.definingEquation p)))]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.residueKernel : Ideal D.R := RingHom.ker (residueMap V D j)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.instIsPrimeResidueKernel : (residueKernel V D j).IsPrime := RingHom.ker_isPrime _

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.localizedSupport : Subalgebra Λ K := localizationAt D.R (residueKernel V D j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.isUnit_algebraMap_residueMap_primeCompl : ∀ y : (residueKernel V D j).primeCompl,
    IsUnit ((algebraMap (UntiltRing V (j (D.C.definingEquation p))) (UntiltField V (j (D.C.definingEquation p)))).comp (residueMap V D j) y) := by
  intro y
  have h : residueMap V D j y ≠ 0 := fun h => y.2 (RingHom.mem_ker.mpr h)
  exact IsLocalization.map_units (UntiltField V _) (⟨_, mem_nonZeroDivisors_of_ne_zero h⟩ : nonZeroDivisors (UntiltRing V _))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.localizedResidueMap : localizedSupport V D j →+* UntiltField V (j (D.C.definingEquation p)) :=
  letI := algebraLocalizationAt D.R (residueKernel V D j)
  haveI := isLocalization_localizationAt D.R (residueKernel V D j) inferInstance
  IsLocalization.lift (M := (residueKernel V D j).primeCompl) (isUnit_algebraMap_residueMap_primeCompl V D j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.localizedResidueMap_coe (x : D.R) :
    localizedResidueMap V D j ⟨x, le_localizationAt _ _ x.2⟩ = algebraMap _ (UntiltField V (j (D.C.definingEquation p))) (residueMap V D j x) := by
  let _ := algebraLocalizationAt D.R (residueKernel V D j)
  have := isLocalization_localizationAt D.R (residueKernel V D j) inferInstance
  exact IsLocalization.lift_eq (M := (residueKernel V D j).primeCompl) (isUnit_algebraMap_residueMap_primeCompl V D j) x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.localizedResidueMap_eq_zero_iff (x : localizedSupport V D j) : localizedResidueMap V D j x = 0 ↔ ¬ IsUnitIn (localizedSupport V D j) (x : K) := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt D.R (residueKernel V D j) inferInstance x x.2
  have hb0 := coe_ne_zero_of_notMem hb
  have e' : x * ⟨b, le_localizationAt _ _ b.2⟩ = ⟨a, le_localizationAt _ _ a.2⟩ := Subtype.ext e
  have he := congrArg (localizedResidueMap V D j) e'
  rw [map_mul, localizedResidueMap_coe, localizedResidueMap_coe] at he
  have hgb : algebraMap _ (UntiltField V (j (D.C.definingEquation p))) (residueMap V D j b) ≠ 0 := by
    have h : residueMap V D j b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  have key : localizedResidueMap V D j x = 0 ↔ a ∈ residueKernel V D j := by
    have h2 : residueMap V D j a = 0 ↔ algebraMap _ (UntiltField V (j (D.C.definingEquation p))) (residueMap V D j a) = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective _ _)).symm
    rw [RingHom.mem_ker, h2, ← he]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right hgb
  rw [key]
  constructor
  · rintro ha ⟨_, hx0, hxi⟩
    have e1 : x * ⟨(x : K)⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have h3 := congrArg (localizedResidueMap V D j) e1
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

end
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift (le_localizationAt)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.exists_map_monomial_eq_teichmuller_mul_of_isLift {n : ℕ} {S : Type u} [CommRing S] (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) :
    ∃ W : WittVector p O, j C.monomial = WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * W := by
  classical
  choose! w _ hw using hL.1
  refine ⟨∏ i, (if i ∈ C.xs then w i ^ C.α i else 1), ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  split_ifs with hi
  · rw [hw i hi, mul_pow]
  · rw [C.α_zero i hi]; simp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift (le_localizationAt)
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUntiltPointOfLift_of_untiltNormIsValuation {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (Λ K κ Kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field κ]
    [CharP κ p] [Field Kb] [Algebra κ Kb] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ}
    {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hN : UntiltNormIsValuation V) :
    ExistsUntiltPointOfLift V Λ K κ Kb hB := by
  intro _ D j τ₀ hL hD
  have hC : UntiltFieldIsValued V := untiltFieldIsValued_of_untiltNormIsValuation V hN
  obtain ⟨hnO, hdom, hmulC, -, -, halg, -⟩ := hC _ hD
  have : IsDomain (UntiltRing V (j (D.C.definingEquation p))) := hdom
  obtain ⟨hT, hmul, -, -, -, h1, -, -, -, -, -⟩ := hN _ hD
  have hΛ : ∀ c : Λ, localizedResidueMap V D j (algebraMap Λ (localizedSupport V D j) c) =
      algebraMap _ (UntiltField V (j (D.C.definingEquation p))) (residueMap V D j (algebraMap Λ D.R c)) := fun c => by
    have h1 : (algebraMap Λ (localizedSupport V D j) c) =
        ⟨algebraMap Λ D.R c, le_localizationAt _ _ (algebraMap Λ D.R c).2⟩ := rfl
    rw [h1, localizedResidueMap_coe]
  have hnorm1 : ∀ x : UntiltRing V (j (D.C.definingEquation p)), untiltRingNorm V (j (D.C.definingEquation p)) x ≤ 1 := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hnO]; exact h1 y
  have hπ : untiltRingNorm V (j (D.C.definingEquation p)) (residueMap V D j D.πR) < 1 := by
    have e : residueMap V D j D.πR = Ideal.Quotient.mk _ (j D.C.monomial) := by
      simp only [residueMap, RingHom.comp_apply, D.hπ, inducedQuotientMap_mk]
    obtain ⟨W, hW⟩ := exists_map_monomial_eq_teichmuller_mul_of_isLift V D.C j τ₀ hL
    rw [e, hnO, hW, hmul, hT]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (h1 W)) hL.2.2
  let P : UntiltPoint V Λ K t :=
    { ξ := j (D.C.definingEquation p)
      dist := hD
      R := localizedSupport V D j
      η := localizedResidueMap V D j
      ker := localizedResidueMap_eq_zero_iff V D j
      adm := fun i => by
        rw [hΛ, halg]
        have hnu : ¬ IsUnit (t i) := by
          have hm : t i ∈ IsLocalRing.maximalIdeal Λ := by
            rw [hB.maxl]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
          exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hm)
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (D.algebraMap_mem_span_uniformizer_of_not_isUnit (t i) hnu)
        rw [← hr, map_mul, ← halg, map_mul, hmulC, halg, halg]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hnorm1 _)) hπ
      bdd := fun c => by rw [hΛ, halg]; exact hnorm1 _ }
  refine ⟨P, fun x => le_localizationAt _ _ x.2, ⟨τ₀, hL⟩, hD, rfl, ?_⟩
  intro x s hs
  show localizedResidueMap V D j ⟨x, le_localizationAt _ _ x.2⟩ = _
  rw [localizedResidueMap_coe]
  simp only [residueMap, RingHom.comp_apply, ← hs, inducedQuotientMap_mk]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUntiltPointOfLiftOfBoundaryParameters_of_valuation {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (Λ K κ Kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field κ]
    [CharP κ p] [Field Kb] [Algebra κ Kb] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ}
    {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hN : UntiltNormIsValuation V) :
    ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB :=
  existsUntiltPointOfLift_of_untiltNormIsValuation V Λ K κ Kb hB hN

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
