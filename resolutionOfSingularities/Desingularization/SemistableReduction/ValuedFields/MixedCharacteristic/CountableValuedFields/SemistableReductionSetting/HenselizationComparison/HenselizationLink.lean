import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.PolynomialFactor
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.HenselianValuationRing
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.HenselLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.HenselizationComparison.HenselizationComparison
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.HenselianCriteria.HenselianCriteria
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.HenselizationLink
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction
open Desingularization.SemistableReduction.RegularModels
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction hiding LocalUniformizationOfClearingDenominators LocalUniformizationOfInvariantEquality LocalUniformizationOfMonomialization IsReductionToLocalUniformization LocalUniformizationOfRefinement LocalUniformizationOfSeparableResidueField LocalUniformizationOfResidueTranscendenceDegree LocalUniformizationOfTranscendenceDegree PolynomialDecomposition exists_chart_at_center denseRange_valuation
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic hiding LocalUniformizationSetting
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction

section
variable {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ} {x : Fin r → Ω}
  {W : Fin s → Ω}

theorem henselization_le (hS : SemistableReductionSetting p w C) {θa θb : Ω} (hb : θb ∈ henselization w (grothendieckGroup C x W θa)) :
    henselization w (grothendieckGroup C x W θb) ⊆ henselization w (grothendieckGroup C x W θa) := by
  have hB := HenselCriterion.isHenselian_of_hensel_condition p w C hS (grothendieckGroup C x W θa)
  refine hB.2.2.1 _ ?_
  obtain ⟨E, hE⟩ := hB.1
  have hle : grothendieckGroup C x W θb ≤ E := by
    rw [grothendieckGroup, IntermediateField.adjoin_le_iff]
    rintro z ((⟨i, rfl⟩ | ⟨l, rfl⟩) | hz)
    · show x i ∈ (E : Set Ω)
      rw [hE]
      exact hB.2.1 (subset_adjoin _ _ (Or.inl (Or.inl ⟨i, rfl⟩)))
    · show W l ∈ (E : Set Ω)
      rw [hE]
      exact hB.2.1 (subset_adjoin _ _ (Or.inl (Or.inr ⟨l, rfl⟩)))
    · rw [Set.mem_singleton_iff.1 hz]
      show θb ∈ (E : Set Ω)
      rw [hE]
      exact hb
  intro z hz
  rw [← hE]
  exact hle hz

end

theorem link_reduction (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : henselizationComparison p w C := by
  intro hp hS r s x W θ hsh
  obtain ⟨m, G, hdeg, hm, hlc, hcb, hsmall, hunit, hind⟩ := exists_factor hsh
  set Gw := G.map (MvPolynomial.aeval W).toRingHom with hGw
  have hW1 : ∀ l, w (W l) ≤ 1 := fun l => (valuation_lift_eq_one hsh l).le
  have hθ1 : w θ ≤ 1 := hsh.2.2.1.1
  have hGc : ∀ i, w (Gw.coeff i) ≤ 1 := fun i => by rw [hGw, Polynomial.coeff_map]; exact hcb i
  have hB := HenselCriterion.isHenselian_of_hensel_condition p w C hS (grothendieckGroup C x W θ)
  have hθK : θ ∈ grothendieckGroup C x W θ := subset_adjoin _ _ (Or.inr rfl)
  obtain ⟨θ', hθ'h, hθ'0, hθ'd, -⟩ := (HenselCriterion.exists_lift_of_isHenselian p w C hp hS).1 (grothendieckGroup C x W θ) Gw θ
    (fun i => ⟨hB.2.1 (by rw [hGw, Polynomial.coeff_map]; exact aeval_mem_ideal θ _), hGc i⟩) (hB.2.1 hθK) hθ1
    (by rw [hunit, one_pow]; exact hsmall)
  rw [hunit] at hθ'd
  have hθ'1 : w θ' ≤ 1 := valuation_le_of_close hθ1 hθ'd
  have hres : TameExtensionCompatibility.ResidueReduction.residueMap w θ' = TameExtensionCompatibility.ResidueReduction.residueMap w θ := by
    have h0 : TameExtensionCompatibility.ResidueReduction.residueMap w (θ' - θ) = 0 := (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff hθ'd.le).2 hθ'd
    rw [TameExtensionCompatibility.ResidueReduction.residue_sub hθ'1 hθ1] at h0
    exact sub_eq_zero.1 h0
  have h1 : henselization w (grothendieckGroup C x W θ') ⊆ henselization w (grothendieckGroup C x W θ) := henselization_le hS hθ'h
  have hB' := HenselCriterion.isHenselian_of_hensel_condition p w C hS (grothendieckGroup C x W θ')
  have hθ'K : θ' ∈ grothendieckGroup C x W θ' := subset_adjoin _ _ (Or.inr rfl)
  have h2 : θ ∈ henselization w (grothendieckGroup C x W θ') := by
    obtain ⟨P0, hP0c, -, hP0r, hP0d⟩ := hsh.2.2.1.2
    set F := P0.map (evalWeight C W) with hF
    have hFc : ∀ i, w (F.coeff i) ≤ 1 := fun i => by
      rw [hF, Polynomial.coeff_map]; exact AbhyankarValuation.eval_le w C W _ (hP0c i) hW1
    have hFd1 : w ((derivative F).eval θ') = 1 := isUnit_of_close _ (valuation_derivative_le F hFc) hθ'1 hθ1 hθ'd hP0d
    have hFs : w (F.eval θ') < 1 :=
      valuation_lt_one_of_close F hFc hθ'1 hθ1 hθ'd (by rw [hP0r, map_zero]; exact zero_lt_one)
    obtain ⟨θ'', hθ''h, hθ''0, hθ''d, -⟩ := (HenselCriterion.exists_lift_of_isHenselian p w C hp hS).1 (grothendieckGroup C x W θ') F θ'
      (fun i => ⟨hB'.2.1 (by
        rw [hF, Polynomial.coeff_map]
        exact AbhyankarValuation.eval_mem_of_isValueIndependent C W _ (fun l => subset_adjoin _ _ (Or.inl (Or.inr ⟨l, rfl⟩))) _), hFc i⟩)
      (hB'.2.1 hθ'K) hθ'1 (by rw [hFd1, one_pow]; exact hFs)
    rw [hFd1] at hθ''d
    have hlt : w (θ'' - θ) < w ((derivative F).eval θ) := by
      rw [hP0d, show θ'' - θ = (θ'' - θ') + (θ' - θ) by ring]
      exact Valuation.map_add_lt w hθ''d hθ'd
    have he : θ'' = θ := (HenselCriterion.exists_lift_of_isHenselian p w C hp hS).2 F θ θ'' hFc hθ1 hP0r hθ''0 hlt
    rw [← he]
    exact hθ''h
  obtain ⟨E, hE⟩ := hB.1
  have himm := (hB.2.2.2 E hE).1
  have happ : ∀ b ∈ grothendieckGroup C x W θ', b ≠ 0 → ∃ c ∈ grothendieckGroup C x W θ, w (b - c) < w b := fun b hb hb0 => by
    have hbE : b ∈ E := by
      show b ∈ (E : Set Ω)
      rw [hE]
      exact h1 (hB'.2.1 hb)
    exact himm b hbE hb0
  have hclose : ∀ {b c : Ω}, w (b - c) < w b → w c = w b := fun {b c} h =>
    Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact h)
  set P := G.map (MvPolynomial.map (valuationRing C w).subtype) with hP
  have hmap : P.map (evalWeight C W) = Gw := by
    rw [hP, Polynomial.map_map, comp_map_sub]
  refine ⟨θ', ⟨hsh.1, hsh.2.1, ⟨hθ'1, P, fun n d => ?_, ?_, by rw [hmap]; exact hθ'0, ?_⟩, ?_, ?_⟩,
    Set.Subset.antisymm h1 (henselization_le hS h2), m, hm, ⟨G, hdeg, hlc, hθ'0⟩, ?_⟩
  · rw [hP, Polynomial.coeff_map, MvPolynomial.coeff_map]
    exact ((G.coeff n).coeff d).2
  · rw [hP, Polynomial.leadingCoeff_map_of_injective (MvPolynomial.map_injective _ (valuationRing C w).subtype_injective),
      ← RingHom.comp_apply, comp_map_sub]
    exact hlc
  · rw [hmap]
    exact isUnit_of_close _ (valuation_derivative_le Gw hGc) hθ'1 hθ1 hθ'd hunit
  · intro b hb hb0
    obtain ⟨c, hc, hbc⟩ := happ b hb hb0
    have hcb := hclose hbc
    have hc0 : c ≠ 0 := fun h => by
      rw [h, sub_zero] at hbc
      exact lt_irrefl _ hbc
    obtain ⟨γ, a, hγ, hw⟩ := hsh.2.2.2.1 c hc hc0
    exact ⟨γ, a, hγ, by rw [← hcb, hw]⟩
  · intro u hu hu1
    obtain ⟨c, hc, huc⟩ := happ u hu (fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1)
    have hc1 : w c = 1 := by rw [hclose huc, hu1]
    rw [hu1] at huc
    obtain ⟨Q, D, hQ, hD, hD1, hcQ⟩ := hsh.2.2.2.2 c hc hc1
    refine ⟨Q, D, hQ, hD, hD1, ?_⟩
    have hQc : ∀ i, w ((Q.map (evalWeight C W)).coeff i) ≤ 1 := fun i => by
      rw [Polynomial.coeff_map]; exact AbhyankarValuation.eval_le w C W _ (hQ i) hW1
    have hD0 : evalWeight C W D ≠ 0 := fun h => by rw [h, map_zero] at hD1; exact zero_ne_one hD1
    have e : u - (Q.map (evalWeight C W)).eval θ' / evalWeight C W D = (u - c) + (c - (Q.map (evalWeight C W)).eval θ / evalWeight C W D) +
        ((Q.map (evalWeight C W)).eval θ - (Q.map (evalWeight C W)).eval θ') / evalWeight C W D := by
      field_simp
      ring
    rw [e]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w huc hcQ) ?_
    rw [map_div₀, hD1, div_one]
    exact lt_of_le_of_lt (valuation_eval_sub_le _ hQc hθ1 hθ'1) (by rw [Valuation.map_sub_swap]; exact hθ'd)
  · intro a ha
    rw [hres] at ha
    exact hind a ha

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.HenselizationLink
