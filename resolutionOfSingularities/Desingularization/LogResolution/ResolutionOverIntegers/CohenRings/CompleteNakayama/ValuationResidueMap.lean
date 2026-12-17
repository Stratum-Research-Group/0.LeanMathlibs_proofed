import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.IdealNormConstantOfPolydiscPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltResidueMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O)

def valuationLtOneIdeal : Ideal O where
  carrier := {c | V.v c < 1}
  add_mem' := fun ha hb => lt_of_le_of_lt (V.v.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left bot_le (V.le_one c)) hx

theorem mem_valuationLtOneIdeal (c : O) : c ∈ valuationLtOneIdeal V ↔ V.v c < 1 := Iff.rfl

instance instIsPrimeValuationLtOneIdeal : (valuationLtOneIdeal V).IsPrime where
  ne_top' := fun h => by
    have : (1 : O) ∈ valuationLtOneIdeal V := h ▸ Submodule.mem_top
    rw [mem_valuationLtOneIdeal, map_one] at this
    exact lt_irrefl _ this
  mem_or_mem' := by
    intro a b h
    rw [mem_valuationLtOneIdeal, mem_valuationLtOneIdeal]
    rw [mem_valuationLtOneIdeal, map_mul] at h
    by_contra hn
    push_neg at hn
    have ha : V.v a = 1 := le_antisymm (V.le_one a) hn.1
    have hb : V.v b = 1 := le_antisymm (V.le_one b) hn.2
    rw [ha, hb, mul_one] at h
    exact lt_irrefl _ h

noncomputable def residueMap {ξ : WittVector p O} (hd : IsDistinguished V ξ) : UntiltRing V ξ →+* O ⧸ valuationLtOneIdeal V :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (valuationLtOneIdeal V)).comp WittVector.constantCoeff) (fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (v_constantCoeff_lt_one_of_mem_span V hd ha))

theorem residueMap_mk {ξ : WittVector p O} (hd : IsDistinguished V ξ) (a : WittVector p O) :
    residueMap V hd (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk (valuationLtOneIdeal V) (WittVector.constantCoeff a) := rfl

theorem residueMap_eq_zero_iff {ξ : WittVector p O} (hd : IsDistinguished V ξ) (a : WittVector p O) :
    residueMap V hd (Ideal.Quotient.mk _ a) = 0 ↔ V.v (WittVector.constantCoeff a) < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem mk_constantCoeff_eq_iff (a b : WittVector p O) : Ideal.Quotient.mk (valuationLtOneIdeal V) (WittVector.constantCoeff a) =
    Ideal.Quotient.mk (valuationLtOneIdeal V) (WittVector.constantCoeff b) ↔
      V.v (WittVector.constantCoeff (a - b)) < 1 := by
  rw [Ideal.Quotient.eq, map_sub]; rfl

theorem untiltNorm_eq_one_of_residueMap_ne_zero {ξ : WittVector p O} (hd : IsDistinguished V ξ) (a : WittVector p O)
    (h : residueMap V hd (Ideal.Quotient.mk _ a) ≠ 0) :
    untiltNorm V ξ a = 1 :=
  le_antisymm ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd).2.2.2.2.2.1 a) (not_lt.1 fun hlt =>
    h ((residueMap_eq_zero_iff V hd a).2 ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftNorm.untiltNorm_lt_one_iff hd a).1 hlt)))
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ}

theorem exists_untiltPoint_of_ringHom (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : IsDistinguished V ξ) (R : Subalgebra Λ K)
    (φ : R →+* UntiltField V ξ)
    (hadm : ∀ i, untiltFieldNorm V ξ (φ (algebraMap Λ R (t i))) < 1)
    (hbdd : ∀ c : Λ, untiltFieldNorm V ξ (φ (algebraMap Λ R c)) ≤ 1) :
    ∃ P : UntiltPoint V Λ K t, P.ξ = ξ ∧ P.R = localizationAt R (RingHom.ker φ) ∧
      ∃ h : ∀ x : R, (x : K) ∈ P.R, ∀ x : R, HEq (P.η ⟨x, h x⟩) (φ x) := by
  have : IsDomain (UntiltRing V ξ) := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hd).2.1
  let q : Ideal R := RingHom.ker φ
  have hq : q.IsPrime := RingHom.ker_isPrime φ
  letI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.algebraLocalizationAt R q
  haveI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.isLocalization_localizationAt R q hq
  have hu : ∀ y : q.primeCompl, IsUnit (φ y) := fun y =>
    isUnit_iff_ne_zero.2 (fun h => y.2 (RingHom.mem_ker.2 h))
  let ηR : localizationAt R q →+* UntiltField V ξ := IsLocalization.lift (M := q.primeCompl) hu
  have hηR : ∀ x : R, ηR ⟨x, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ x.2⟩ = φ x := fun x =>
    IsLocalization.lift_eq (M := q.primeCompl) hu x
  have hker : ∀ x : localizationAt R q, ηR x = 0 ↔ ¬ IsUnitIn (localizationAt R q) (x : K) := by
    intro x
    obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt R q hq x x.2
    have hb0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
    have e' : x * ⟨b, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2⟩ =
        ⟨a, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2⟩ := Subtype.ext e
    have he := congrArg ηR e'
    rw [map_mul, hηR, hηR] at he
    have hgb : φ b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
    have key : ηR x = 0 ↔ a ∈ q := by
      rw [RingHom.mem_ker, ← he]
      constructor
      · intro h; rw [h, zero_mul]
      · intro h; exact (mul_eq_zero.mp h).resolve_right hgb
    rw [key]
    constructor
    · rintro ha ⟨_, hx0, hxi⟩
      have e1 : x * ⟨(x : K)⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
      have h3 := congrArg ηR e1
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
        exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2)
          (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt _ _ ha)
  have hΛR : ∀ a : Λ, ηR (algebraMap Λ (localizationAt R q) a) = φ (algebraMap Λ R a) := fun a => by
    have h1 : (algebraMap Λ (localizationAt R q) a) =
        ⟨algebraMap Λ R a, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (algebraMap Λ R a).2⟩ := rfl
    rw [h1, hηR]
  refine ⟨⟨ξ, hd, localizationAt R q, ηR, hker, fun i => by rw [hΛR]; exact hadm i,
    fun c => by rw [hΛR]; exact hbdd c⟩,
    rfl, rfl, fun x => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ x.2, fun x => heq_of_eq ?_⟩
  exact hηR x
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
