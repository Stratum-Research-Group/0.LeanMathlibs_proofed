import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.BoundaryComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0}

def IsDiscretelyValued (vk : Valuation k ℝ≥0) : Prop := ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧ ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1

theorem isUnit_iff_valuation_eq_one {x : vk.integer} : IsUnit x ↔ vk (x : k) = 1 :=
  (Valuation.integer.integers vk).isUnit_iff_valuation_eq_one

theorem exists_valuation_div_pow_eq_one {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1) (hun : ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1) {x : k} (hx0 : x ≠ 0)
    (hx : vk x ≤ 1) : ∃ n : ℕ, vk (x / ϖ ^ n) = 1 := by
  classical
  have hvx : 0 < vk x := zero_lt_iff.2 ((Valuation.ne_zero_iff vk).2 hx0)
  have hvϖ : 0 < vk ϖ := zero_lt_iff.2 ((Valuation.ne_zero_iff vk).2 h0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hvx hlt
  have hex : ∃ n : ℕ, ¬ vk (x / ϖ ^ n) ≤ 1 := by
    refine ⟨N, ?_⟩
    rw [map_div₀, map_pow, not_le, one_lt_div (pow_pos hvϖ N)]
    exact hN
  have hn0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, pow_zero, div_one] at this
    exact this hx
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hle : vk (x / ϖ ^ j) ≤ 1 := by
    by_contra hc
    exact Nat.find_min hex (by omega : j < Nat.find hex) hc
  refine ⟨j, le_antisymm hle (not_lt.1 fun hl => ?_)⟩
  have h2 := hun _ hl
  have h3 := Nat.find_spec hex
  rw [hj, pow_succ, ← div_div] at h3
  exact h3 h2

theorem isDiscreteValuationRing_integer (h : IsDiscretelyValued vk) : IsDiscreteValuationRing vk.integer := by
  obtain ⟨ϖ, h0, hlt, hun⟩ := h
  have hvϖ : 0 < vk ϖ := zero_lt_iff.2 ((Valuation.ne_zero_iff vk).2 h0)
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨ϖ, hlt.le⟩, ⟨fun hu => hlt.ne (isUnit_iff_valuation_eq_one.1 hu), ?_⟩, ?_⟩
  · intro a b hab
    by_contra hc
    rw [not_or] at hc
    have ha : vk (a : k) < 1 := lt_of_le_of_ne a.2 fun e => hc.1 (isUnit_iff_valuation_eq_one.2 e)
    have hb : vk (b : k) < 1 := lt_of_le_of_ne b.2 fun e => hc.2 (isUnit_iff_valuation_eq_one.2 e)
    have e : ϖ = (a : k) * (b : k) := congrArg Subtype.val hab
    have h1 : vk (a : k) ≤ vk ϖ := by
      have := hun _ ha
      rw [map_div₀, div_le_one hvϖ] at this
      exact this
    have h2 : vk ϖ = vk (a : k) * vk (b : k) := by rw [← map_mul, ← e]
    have h3 : vk (a : k) * vk (b : k) < vk ϖ := by
      calc vk (a : k) * vk (b : k) ≤ vk ϖ * vk (b : k) := mul_le_mul_left h1 _
        _ < vk ϖ * 1 := mul_lt_mul_of_pos_left hb hvϖ
        _ = vk ϖ := mul_one _
    exact h3.ne h2.symm
  · intro x hx0
    have hx0' : (x : k) ≠ 0 := fun e => hx0 (Subtype.ext e)
    obtain ⟨n, hn⟩ := exists_valuation_div_pow_eq_one h0 hlt hun hx0' x.2
    refine ⟨n, ((isUnit_iff_valuation_eq_one (x := ⟨(x : k) / ϖ ^ n, hn.le⟩)).2 hn).unit, Subtype.ext ?_⟩
    show ϖ ^ n * ((x : k) / ϖ ^ n) = x
    field_simp

theorem isNoetherianRing_integer (h : IsDiscretelyValued vk) : IsNoetherianRing vk.integer := by
  have := isDiscreteValuationRing_integer h
  infer_instance

variable {K : Type u} [Field K] [Algebra k K]

theorem isNoetherianRing_of_isAffineChart (h : IsDiscretelyValued vk) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) : IsNoetherianRing A := by
  have := isNoetherianRing_integer h
  have : Algebra.FiniteType vk.integer A := (Subalgebra.fg_iff_finiteType A).1 hA.1
  exact Algebra.FiniteType.isNoetherianRing vk.integer A

variable [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isNoetherianRing_of_isPoint (hB : SpecLocalizationProperties vk) (h : IsDiscretelyValued vk) {R : Subalgebra vk.integer K} (hR : IsPoint R) : IsNoetherianRing R := by
  obtain ⟨A, hA, hRA⟩ := hR
  have hle : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨p, hp, _, _, hloc⟩ := hB.atPrime hle hRA
  have := isNoetherianRing_of_isAffineChart h hA
  letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  exact IsLocalization.isNoetherianRing p.primeCompl R inferInstance

theorem valuationRing_of_isValuationSubalgebra {ξ : Subalgebra vk.integer K} (hv : IsValuationSubalgebra ξ) : ValuationRing ξ := by
  suffices hp : PreValuationRing ξ from {}
  refine ⟨fun a b => ?_⟩
  by_cases hb : b = 0
  · exact ⟨0, Or.inl (by rw [hb, mul_zero])⟩
  by_cases ha : a = 0
  · exact ⟨0, Or.inr (by rw [ha, mul_zero])⟩
  have ha' : (a : K) ≠ 0 := fun e => ha (Subtype.ext e)
  have hb' : (b : K) ≠ 0 := fun e => hb (Subtype.ext e)
  rcases hv ((a : K) / b) with hc | hc
  · refine ⟨⟨_, hc⟩, Or.inr (Subtype.ext ?_)⟩
    show (b : K) * ((a : K) / b) = a
    field_simp
  · refine ⟨⟨_, hc⟩, Or.inl (Subtype.ext ?_)⟩
    show (a : K) * ((a : K) / b)⁻¹ = b
    field_simp

theorem isDiscreteValuationRing_of_isRankOneValuation (hB : SpecLocalizationProperties vk) (h : IsDiscretelyValued vk) {ξ : Subalgebra vk.integer K} (hp : IsPoint ξ) (h1 : IsRankOneValuation ξ) :
    IsDiscreteValuationRing ξ := by
  have := isNoetherianRing_of_isPoint hB h hp
  have := valuationRing_of_isValuationSubalgebra h1.1
  have : IsPrincipalIdealRing ξ := ((IsBezout.tfae (R := ξ)).out 1 2).1 ‹_›
  refine { not_a_field' := fun hbot => h1.2.1 ?_ }
  have hu : ∀ x ∈ ξ, x ≠ 0 → x⁻¹ ∈ ξ := by
    intro x hx hx0
    have : IsUnit (⟨x, hx⟩ : ξ) := by
      by_contra hn
      have hm : (⟨x, hx⟩ : ξ) ∈ IsLocalRing.maximalIdeal ξ := (IsLocalRing.mem_maximalIdeal _).2 hn
      rw [hbot] at hm
      exact hx0 (congrArg Subtype.val ((Submodule.mem_bot _).1 hm))
    exact ((MonomialGenerators.isUnitIn_coe_iff ξ ⟨x, hx⟩).2 this).2.2
  refine eq_top_iff.2 fun x _ => ?_
  rcases h1.1 x with hx | hx
  · exact hx
  · by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    · simpa using hu _ hx (inv_ne_zero hx0)

theorem isRankOneValuation_of_isBoundaryComponent (hB : SpecLocalizationProperties vk) (hK : KrullDomainProperty vk) {π : IdealSheaf vk K} {ξ : Subalgebra vk.integer K} (hp : IsPoint ξ)
    (hc : IsBoundaryComponent π ξ) : IsRankOneValuation ξ := by
  obtain ⟨g, hg⟩ := MonomialGenerators.exists_isMonomialGenerator_of_isBoundaryComponent hc
  have hloc := (hB.pt hp).1
  exact (hK.minimal hp hg.1.1 (MonomialGenerators.ne_zero_of_isMonomialGenerator hg) (hB.self hloc) hg.2.1).2
    (fun ξ' h1 h2 => MonomialGenerators.eq_of_mem_spec_of_not_isUnitIn_generator hB hloc hc hg h1 h2)

theorem mem_iff_forall_isDiscreteValuationRing_mem (hB : SpecLocalizationProperties vk) (hK : KrullDomainProperty vk) (h : IsDiscretelyValued vk) {R : Subalgebra vk.integer K} {x : K} (hR : IsPoint R) :
    x ∈ R ↔ ∀ ξ ∈ spec R, IsDiscreteValuationRing ξ → x ∈ ξ := by
  constructor
  · intro hx ξ hξ _
    exact (hB.spec_iff.1 hξ).2.1 hx
  · intro hall
    obtain ⟨A, hA, hRA⟩ := id hR
    exact (hK.mem hR).2 fun ξ hξ h1 => hall ξ hξ (isDiscreteValuationRing_of_isRankOneValuation hB h ⟨A, hA, hB.trans hRA hξ⟩ h1)

end
end Desingularization.SemistableReduction.LevelIdeals
