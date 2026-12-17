import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosure
open IsLocalRing NNReal

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation

theorem realValuation_lt_one_iff_mem_maximalIdeal {K : Type u} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V] (z : V) :
    realValuation V (z : K) < 1 ↔ z ∈ maximalIdeal V := by
  constructor
  · intro h
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_left_inv
    have e : realValuation V (b : K) * realValuation V (z : K) = 1 := by
      have hbz : ((b * z : V) : K) = (b : K) * (z : K) := rfl
      rw [← map_mul, ← hbz, hb]
      exact map_one _
    have hb1 : realValuation V (b : K) ≤ 1 := (realValuation_le_one_iff V _).2 b.2
    have hlt : realValuation V (b : K) * realValuation V (z : K) < 1 := by
      calc realValuation V (b : K) * realValuation V (z : K) ≤ 1 * realValuation V (z : K) :=
            mul_le_mul_of_nonneg_right hb1 (by positivity)
        _ < 1 := by rw [one_mul]; exact h
    rw [e] at hlt
    exact lt_irrefl _ hlt
  · intro h
    by_cases hz : (z : K) = 0
    · rw [hz, map_zero]; exact zero_lt_one
    · exact realValuation_lt_one V hz ((ValuationSubring.valuation_lt_one_iff V z).1 h)

theorem exists_dvr_hom_ker_eq_prime {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (q : Ideal B) [q.IsPrime] (t : B)
    (ht : t ∈ maximalIdeal B) (htq : t ∉ q) :
    ∃ (V : ValuationSubring (FractionRing (B ⧸ q))) (_ : IsDiscreteValuationRing V) (φ : B →+* V),
      (∀ b, φ b = 0 ↔ b ∈ q) ∧ (∀ b, realValuation V (φ b : FractionRing (B ⧸ q)) < 1 ↔ b ∈ maximalIdeal B) := by
  set f := algebraMap (B ⧸ q) (FractionRing (B ⧸ q)) with hf
  have hfi : Function.Injective f := IsFractionRing.injective _ _
  let S : Subring (FractionRing (B ⧸ q)) := f.range
  have hSn : IsNoetherianRing S := isNoetherianRing_range f
  have hfrac : ∀ z : FractionRing (B ⧸ q), ∃ a b : S, b ≠ 0 ∧ z * b = a := by
    intro z
    obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (B ⧸ q)) z
    refine ⟨⟨f a, a, rfl⟩, ⟨f b, b, rfl⟩, ?_, hz⟩
    intro e
    have e' : f b = 0 := congrArg Subtype.val e
    exact nonZeroDivisors.ne_zero b.2 (hfi (by rw [e', map_zero]))
  let g : B →+* S := f.rangeRestrict.comp (Ideal.Quotient.mk q)
  have hg : ∀ b, ((g b : S) : FractionRing (B ⧸ q)) = f (Ideal.Quotient.mk q b) := fun b => rfl
  have hgs : Function.Surjective g :=
    f.rangeRestrict_surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker g = q := by
    ext b
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro e
      have e' : f (Ideal.Quotient.mk q b) = 0 := by rw [← hg, e]; rfl
      exact hfi (by rw [e', map_zero])
    · intro e
      apply Subtype.ext
      rw [hg, e, map_zero]; rfl
  let 𝔞 : Ideal S := (maximalIdeal B).map g
  have h0 : 𝔞 ≠ ⊥ := by
    intro e
    have hm : g t ∈ 𝔞 := Ideal.mem_map_of_mem g ht
    rw [e, Ideal.mem_bot] at hm
    exact htq (by rw [← hker, RingHom.mem_ker]; exact hm)
  have h1 : 𝔞 ≠ ⊤ := by
    intro e
    have hc := Ideal.comap_map_of_surjective g hgs (maximalIdeal B)
    change Ideal.comap g 𝔞 = _ at hc
    rw [e, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, hker,
      sup_eq_left.2 (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))] at hc
    exact (maximalIdeal.isMaximal B).ne_top hc.symm
  obtain ⟨V, hD, hSV, hlt⟩ := Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation.exists_dvr_valuation_lt_one_of_ne_bot_ne_top S hfrac 𝔞 h0 h1
  let φ : B →+* V := (f.comp (Ideal.Quotient.mk q)).codRestrict V (fun b => hSV (g b))
  have hφ : ∀ b, ((φ b : V) : FractionRing (B ⧸ q)) = f (Ideal.Quotient.mk q b) := fun b => rfl
  refine ⟨V, hD, φ, fun b => ?_, fun b => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro e
      have e' : f (Ideal.Quotient.mk q b) = 0 := by rw [← hφ, e]; rfl
      exact hfi (by rw [e', map_zero])
    · intro e
      apply Subtype.ext
      rw [hφ, e, map_zero]; rfl
  · rw [realValuation_lt_one_iff_mem_maximalIdeal V (φ b)]
    constructor
    · intro h
      by_contra hb
      have hu : IsUnit b := by
        by_contra hu'
        exact hb ((mem_maximalIdeal _).2 hu')
      exact ((mem_maximalIdeal _).1 h) (hu.map φ)
    · intro hb
      rw [ValuationSubring.valuation_lt_one_iff]
      exact hlt (g b) (Ideal.mem_map_of_mem g hb)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal
