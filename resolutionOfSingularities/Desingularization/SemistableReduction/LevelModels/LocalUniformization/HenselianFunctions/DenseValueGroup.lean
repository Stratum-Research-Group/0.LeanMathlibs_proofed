import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace NormValuationBounds
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem mem_of_mem_ring {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) : ∀ f ∈ C.R, f ∈ K := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem normValuation_le_one_of_mem_ring {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) : ∀ f ∈ C.R, normValuation Ω f ≤ 1 := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  rw [map_div₀, h1, div_one]
  exact hB.2.1 g hg

theorem nnnorm_le_div_of_norm_gap {K : IntermediateField k Ω} {a b : ℝ≥0} (hab : a < b) (hb : b ≤ 1)
    (h : ∀ r ∈ K, a < ‖r‖₊ → b ≤ ‖r‖₊) : ∀ r ∈ K, ‖r‖₊ < 1 → ‖r‖₊ ≤ a / b := by
  intro r hr hr1
  by_contra hlt
  rw [not_le] at hlt
  have hb0 : 0 < b := lt_of_le_of_lt zero_le hab
  have hex : ∃ n : ℕ, ‖r‖₊ ^ n < b := exists_pow_lt_of_lt_one hb0 hr1
  classical
  have hnb : ‖r‖₊ ^ Nat.find hex < b := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hnb
    exact absurd hb (not_le.2 hnb)
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hm : b ≤ ‖r‖₊ ^ m := by
    have := Nat.find_min hex (show m < Nat.find hex by rw [hm']; exact Nat.lt_succ_self m)
    exact not_lt.1 this
  rw [hm'] at hnb
  have ha : a < ‖r ^ (m + 1)‖₊ := by
    rw [nnnorm_pow, pow_succ]
    calc a = b * (a / b) := (mul_div_cancel₀ a hb0.ne').symm
      _ < b * ‖r‖₊ := mul_lt_mul_of_pos_left hlt hb0
      _ ≤ ‖r‖₊ ^ m * ‖r‖₊ := mul_le_mul_of_nonneg_right hm zero_le
  have := h _ (pow_mem hr _) ha
  rw [nnnorm_pow] at this
  exact absurd hnb (not_lt.2 this)

end NormValuationBounds

namespace NormValuationBounds
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem numInteriorCoord_pos_of_hasPositiveCorank {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (hP : HasPositiveCorank (normValuation Ω) K) : 0 < C.c := by
  rcases Nat.eq_zero_or_pos C.c with h0 | h0
  · exfalso
    have h1 := C.dim_eq
    rw [h0, add_zero, C.r_eq, C.s_eq] at h1
    unfold HasPositiveCorank at hP
    rw [h1] at hP
    exact lt_irrefl _ hP
  · exact h0

end NormValuationBounds

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.NormValuationBounds in
theorem denseValueGroupOfPositiveCorank_of_isGround (hg : GroundFields.IsGround k Ω (normValuation Ω)) (hDiv : DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) : DenseValueGroupOfPositiveCorank k Ω := by
  intro _ _ _ hBig K _ hE hF hP a b hab hb
  classical
  by_contra hcon
  have hgap : ∀ r ∈ K, a < ‖r‖₊ → b ≤ ‖r‖₊ := fun r hr ha => by
    by_contra hlt
    exact hcon ⟨r, hr, ha, not_le.1 hlt⟩
  have hγ := nnnorm_le_div_of_norm_gap hab hb hgap
  set γ := a / b with hγdef
  have hb0 : 0 < b := lt_of_le_of_lt zero_le hab
  have hγ1 : γ < 1 := by rw [hγdef, div_lt_one hb0]; exact hab
  have hw := hg
  obtain ⟨C₀, -⟩ := id hF
  have hsq : NNReal.sqrt γ < 1 := by have h := NNReal.sqrt_lt_sqrt.2 hγ1; rwa [NNReal.sqrt_one] at h
  obtain ⟨C, -, hCe⟩ := ((GroundFields.expNegEpsBoundedMonotoneTendsToOne_of_isGround hw hDiv) K hE C₀).2.2.2 hF _ hsq
  have he1 : C.expNegEps ≤ 1 := ((GroundFields.expNegEpsBoundedMonotoneTendsToOne_of_isGround hw hDiv) K hE C).1
  have hind := ((GroundFields.chartHasStandardPresentation hw) K C).1
  have hc := numInteriorCoord_pos_of_hasPositiveCorank C hP
  set j : Fin C.c := ⟨0, hc⟩
  set i₀ : C.CoordinateIndex := Sum.inr (Sum.inl j) with hi₀
  have hty : C.coord i₀ = C.y j := rfl
  have hy0 : C.y j ≠ 0 := by rw [← hty]; exact hind.ne_zero i₀
  obtain ⟨hyR, hy1⟩ := C.y_mem j
  have hyK : C.y j ∈ K := mem_of_mem_ring C _ hyR
  have hyγ : ‖C.y j‖₊ ≤ γ := hγ _ hyK hy1
  have hK : C.R ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := fun f hf => mem_of_mem_ring C f hf
  set P₀ : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
    (K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).val.comp (Subalgebra.inclusion hK) with hP₀
  have hP₀f : ∀ f : C.R, P₀ f = (f : Ω) := fun f => rfl
  have hcent : IsCentred (normValuation Ω) C P₀ := fun f => by
    rw [hP₀f]; exact ⟨normValuation_le_one_of_mem_ring C _ f.2, id⟩
  set T : C.CoordinateIndex → Ω := fun i => if i = i₀ then 0 else C.coord i with hT
  have hnu : C.logScale i₀ = 1 := rfl
  have hTn : ∀ i (f n : C.R), (f : Ω) = C.coord i → (n : Ω) = C.logScale i → normValuation Ω (T i - P₀ f) < normValuation Ω (P₀ n) := by
    intro i f n hf hn
    rw [hP₀f, hP₀f, hf, hn, hT]
    by_cases hi : i = i₀
    · subst hi; simp only [if_true, zero_sub, Valuation.map_neg]; rw [hty, hnu, map_one]; exact hy1
    · simp only [hi, if_false, sub_self, map_zero]
      refine (normValuation Ω).pos_iff.2 ?_
      rcases i with i | i
      · exact C.valIndep.1 i
      · exact one_ne_zero
  obtain ⟨Q, ⟨hQt, hQ1⟩, -⟩ := (GroundFields.existsUniquePointWithCoordinates_of_isGround hw) K C Ω (normValuation Ω) P₀ hcent T hTn
  have hnear : IsNear (normValuation Ω) C P₀ Q ‖C.y j‖₊ := by
    refine ⟨hQ1, fun i f n hf hn => ?_⟩
    rw [hQt i f hf, hP₀f, hP₀f, hf, hT]
    by_cases hi : i = i₀
    · subst hi
      have hn1 : (n : Ω) = 1 := hn
      simp only [if_true, zero_sub, Valuation.map_neg, hn1, map_one, mul_one]
      rw [hty]; exact le_rfl
    · simp only [hi, if_false, sub_self, map_zero]; exact zero_le
  have hlt : ‖C.y j‖₊ < C.expNegEps ^ 2 := by
    calc ‖C.y j‖₊ ≤ γ := hyγ
      _ = NNReal.sqrt γ ^ 2 := (NNReal.sq_sqrt γ).symm
      _ < C.expNegEps ^ 2 := pow_lt_pow_left₀ hCe zero_le two_ne_zero
  obtain ⟨Q', hQ'e, hQ'⟩ := (GroundFields.nearPointExtendsToField_of_isGround hw hDiv) K hE C Ω (normValuation Ω) K.val P₀ Q ‖C.y j‖₊ (fun f => rfl)
    (fun f g h => h) hnear hlt
  have hQy : Q' ⟨C.y j, hyK⟩ = 0 := by
    have h1 := hQ'e ⟨C.y j, hyR⟩ ⟨C.y j, hyK⟩ rfl
    have h2 := hQt i₀ ⟨C.y j, hyR⟩ hty.symm
    rw [h1, h2, hT]; simp
  have h3 := hQ' ⟨C.y j, hyK⟩
  rw [hQy] at h3
  have h4 : ‖C.y j‖₊ * C.expNegEps ≤ ‖C.y j‖₊ * ‖C.y j‖₊ := by
    simpa [normValuation_apply] using h3
  have hpos : 0 < ‖C.y j‖₊ := nnnorm_pos.2 hy0
  have h5 : C.expNegEps ≤ ‖C.y j‖₊ := le_of_mul_le_mul_left h4 hpos
  have h6 : C.expNegEps ^ 2 ≤ C.expNegEps := pow_le_of_le_one zero_le he1 two_ne_zero
  exact absurd (hlt.trans_le (h6.trans h5)) (lt_irrefl _)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
