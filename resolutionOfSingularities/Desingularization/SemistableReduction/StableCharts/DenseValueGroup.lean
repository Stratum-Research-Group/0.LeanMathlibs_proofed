import Desingularization.SemistableReduction.StableCharts.ChartTowerCommutators
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
namespace NormValuation
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem mem_of_mem_localRing {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K) : ∀ f ∈ C.R, f ∈ K := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem normValuation_le_one_of_mem_localRing {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K) : ∀ f ∈ C.R, normValuation Ω f ≤ 1 := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  rw [map_div₀, h1, div_one]
  exact hB.2.1 g hg

theorem nnnorm_le_div_of_gap {K : IntermediateField k Ω} {a b : ℝ≥0} (hab : a < b) (hb : b ≤ 1)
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

end NormValuation

namespace NormValuation
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isTrivialOnBase_of_largeField (hB : LargeField k Ω) : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := by
  intro c hc
  rw [normValuation_apply]
  ext
  simpa using hB.triv c hc

theorem numParameters_pos {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K) (hP : HasPosCorank (normValuation Ω) K) : 0 < C.c := by
  rcases Nat.eq_zero_or_pos C.c with h0 | h0
  · exfalso
    have h1 := C.dim_eq
    rw [h0, add_zero, C.r_eq, C.s_eq] at h1
    unfold HasPosCorank at hP
    rw [h1] at hP
    exact lt_irrefl _ hP
  · exact h0

end NormValuation

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.SemistableReduction.FormalFlows.NormValuation in
theorem denseValueGroup : DenseValueGroup k Ω := by
  intro _ _ _ hBig K _ hE hF hP a b hab hb
  classical
  by_contra hcon
  have hgap : ∀ r ∈ K, a < ‖r‖₊ → b ≤ ‖r‖₊ := fun r hr ha => by
    by_contra hlt
    exact hcon ⟨r, hr, ha, not_le.1 hlt⟩
  have hγ := nnnorm_le_div_of_gap hab hb hgap
  set γ := a / b with hγdef
  have hb0 : 0 < b := lt_of_le_of_lt zero_le hab
  have hγ1 : γ < 1 := by rw [hγdef, div_lt_one hb0]; exact hab
  have hw := isTrivialOnBase_of_largeField hBig
  obtain ⟨C₀, -⟩ := id hF
  have hsq : NNReal.sqrt γ < 1 := by have h := NNReal.sqrt_lt_sqrt.2 hγ1; rwa [NNReal.sqrt_one] at h
  obtain ⟨C, -, hCe⟩ := ((TrivialOnBase.expNegEpsMonotoneTendstoOne_of_isTrivialOnBase hw) K hE C₀).2.2.2 hF _ hsq
  have he1 : C.infLogJacobianValuation ≤ 1 := ((TrivialOnBase.expNegEpsMonotoneTendstoOne_of_isTrivialOnBase hw) K hE C).1
  have hind := ((TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw) K C).1
  have hc := numParameters_pos C hP
  set j : Fin C.c := ⟨0, hc⟩
  set i₀ : C.CoordinateIndex := Sum.inr (Sum.inl j) with hi₀
  have hty : C.coordinates i₀ = C.y j := rfl
  have hy0 : C.y j ≠ 0 := by rw [← hty]; exact hind.ne_zero i₀
  obtain ⟨hyR, hy1⟩ := C.y_mem j
  have hyK : C.y j ∈ K := mem_of_mem_localRing C _ hyR
  have hyγ : ‖C.y j‖₊ ≤ γ := hγ _ hyK hy1
  have hK : C.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_localRing C f hf
  set P₀ : C.R →ₐ[k] Ω := (K.val).comp (Subalgebra.inclusion hK) with hP₀
  have hP₀f : ∀ f : C.R, P₀ f = (f : Ω) := fun f => rfl
  have hcent : IsCentred (normValuation Ω) C P₀ := fun f => by
    rw [hP₀f]; exact ⟨normValuation_le_one_of_mem_localRing C _ f.2, id⟩
  set T : C.CoordinateIndex → Ω := fun i => if i = i₀ then 0 else C.coordinates i with hT
  have hTn : ∀ i (f : C.R), (f : Ω) = C.coordinates i → normValuation Ω (T i - P₀ f) < 1 := by
    intro i f hf
    rw [hP₀f, hf, hT]
    by_cases hi : i = i₀
    · subst hi; simp only [if_true, zero_sub, Valuation.map_neg]; rw [hty]; exact hy1
    · simp only [hi, if_false, sub_self, map_zero]; exact zero_lt_one
  obtain ⟨Q, ⟨hQt, hQ1⟩, -⟩ := (TrivialOnBase.existsUniquePointOfCoordinates_of_isTrivialOnBase hw) K C Ω (normValuation Ω) P₀ hcent T hTn
  have hnear : Desingularization.SemistableReduction.Charts.IsNear (normValuation Ω) C P₀ Q ‖C.y j‖₊ := by
    refine ⟨hQ1, fun i f n hf hn => ?_⟩
    rw [hQt i f hf, hP₀f, hP₀f, hf, hT]
    by_cases hi : i = i₀
    · subst hi
      have hn1 : (n : Ω) = 1 := hn
      simp only [if_true, zero_sub, Valuation.map_neg, hn1, map_one, mul_one]
      rw [hty]; exact le_rfl
    · simp only [hi, if_false, sub_self, map_zero]; exact zero_le
  have hlt : ‖C.y j‖₊ < C.infLogJacobianValuation ^ 2 := by
    calc ‖C.y j‖₊ ≤ γ := hyγ
      _ = NNReal.sqrt γ ^ 2 := (NNReal.sq_sqrt γ).symm
      _ < C.infLogJacobianValuation ^ 2 := pow_lt_pow_left₀ hCe zero_le two_ne_zero
  obtain ⟨Q', hQ'e, hQ'⟩ := (TrivialOnBase.existsLiftOfNearPoint_of_isTrivialOnBase hw) K hE C hK Ω (normValuation Ω) K.val Q ‖C.y j‖₊ (fun f => rfl) hnear hlt
  have hQy : Q' ⟨C.y j, hyK⟩ = 0 := by
    have h1 := hQ'e ⟨C.y j, hyR⟩
    have h2 := hQt i₀ ⟨C.y j, hyR⟩ hty.symm
    rw [h1, h2, hT]; simp
  have h3 := hQ' ⟨C.y j, hyK⟩
  rw [hQy] at h3
  have h4 : ‖C.y j‖₊ * C.infLogJacobianValuation ≤ ‖C.y j‖₊ * ‖C.y j‖₊ := by
    simpa [normValuation_apply] using h3
  have hpos : 0 < ‖C.y j‖₊ := nnnorm_pos.2 hy0
  have h5 : C.infLogJacobianValuation ≤ ‖C.y j‖₊ := le_of_mul_le_mul_left h4 hpos
  have h6 : C.infLogJacobianValuation ^ 2 ≤ C.infLogJacobianValuation := pow_le_of_le_one zero_le he1 two_ne_zero
  exact absurd (hlt.trans_le (h6.trans h5)) (lt_irrefl _)

end Desingularization.SemistableReduction.FormalFlows
