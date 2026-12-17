import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerSpanConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.mk_mul_eq_mk_mul_of_both_matched {O : Type*} [CommRing O] [NoZeroDivisors O] (ϖ : O)
    {la la' X T T' T₁ S S₁ D D₁ A B τ z : O}
    (hτ : τ ≠ 0) (hT' : T' = τ * A) (hT₁ : T₁ = τ * B)
    (hl : la * T = X) (hl' : la' * T' = X) (hrel : T₁ - T = ϖ * T * z)
    (hAB : IsUnit A ∨ IsUnit B)
    (hSD : Ideal.Quotient.mk (Ideal.span {ϖ}) (S₁ * A) = Ideal.Quotient.mk _ (B * D₁))
    (hS : Ideal.Quotient.mk (Ideal.span {ϖ}) S = Ideal.Quotient.mk _ S₁)
    (hD : Ideal.Quotient.mk (Ideal.span {ϖ}) D = Ideal.Quotient.mk _ D₁) :
    Ideal.Quotient.mk (Ideal.span {ϖ}) (la' * D) = Ideal.Quotient.mk _ (la * S) := by
  subst hT' hT₁
  have h0 : τ * (la' * A * (1 + ϖ * z) - la * B) = 0 := by
    linear_combination (1 + ϖ * z) * hl' - (1 + ϖ * z) * hl - la * hrel
  have h1 : la' * A * (1 + ϖ * z) = la * B :=
    sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hτ)
  have hϖ : Ideal.Quotient.mk (Ideal.span {ϖ}) ϖ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ϖ)
  have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {ϖ})) h1
  simp only [map_mul, map_add, map_one, hϖ, zero_mul, add_zero, mul_one] at h2 hSD ⊢
  rcases hAB with hA | hB
  · have hu := hA.map (Ideal.Quotient.mk (Ideal.span {ϖ}))
    refine hu.mul_left_cancel ?_
    linear_combination (Ideal.Quotient.mk (Ideal.span {ϖ}) A * Ideal.Quotient.mk _ la') * hD -
      (Ideal.Quotient.mk (Ideal.span {ϖ}) A * Ideal.Quotient.mk _ la) * hS -
      Ideal.Quotient.mk (Ideal.span {ϖ}) la * hSD + Ideal.Quotient.mk (Ideal.span {ϖ}) D₁ * h2
  · have hu := hB.map (Ideal.Quotient.mk (Ideal.span {ϖ}))
    refine hu.mul_left_cancel ?_
    linear_combination (Ideal.Quotient.mk (Ideal.span {ϖ}) B * Ideal.Quotient.mk _ la') * hD -
      (Ideal.Quotient.mk (Ideal.span {ϖ}) B * Ideal.Quotient.mk _ la) * hS -
      Ideal.Quotient.mk (Ideal.span {ϖ}) la' * hSD + Ideal.Quotient.mk (Ideal.span {ϖ}) S₁ * h2

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.noZeroDivisors (Vp : PerfectCompleteValuation p O) : NoZeroDivisors O := by
  refine ⟨fun {x y} h => ?_⟩
  have := congrArg Vp.v h
  rw [map_mul, map_zero, mul_eq_zero] at this
  exact this.imp (Vp.eq_zero _) (Vp.eq_zero _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.exists_constantCoeff_mul_sub_mem_span_of_teichmuller (Vp : PerfectCompleteValuation p O) (hC : MemSpanOfTeichmullerMulMemSpan Vp) (ξ : WittVector p O) (hξ : IsDistinguished Vp ξ) (ϖ : O)
    (hX : ∀ x ∈ Ideal.span {ξ}, WittVector.constantCoeff x ∈ Ideal.span {ϖ})
    (s₁ d₁ t t' w₁ w₂ : WittVector p O) (τ₁ τ₂ : O) (h1 : τ₁ ≠ 0) (h2 : τ₂ ≠ 0)
    (hw₁ : IsUnit w₁) (hw₂ : IsUnit w₂)
    (ht : t = WittVector.teichmuller p τ₁ * w₁) (ht' : t' = WittVector.teichmuller p τ₂ * w₂)
    (hE : s₁ * t' - t * d₁ ∈ Ideal.span {ξ}) :
    ∃ τ A B : O, τ ≠ 0 ∧ WittVector.constantCoeff t' = τ * A ∧ WittVector.constantCoeff t = τ * B ∧
      (IsUnit A ∨ IsUnit B) ∧
      WittVector.constantCoeff s₁ * A - B * WittVector.constantCoeff d₁ ∈ Ideal.span {ϖ} := by
  have cT : ∀ a : O, WittVector.constantCoeff (WittVector.teichmuller p a) = a :=
    fun a => WittVector.teichmuller_coeff_zero p a
  subst ht ht'
  rcases le_total (Vp.v τ₁) (Vp.v τ₂) with hle | hle
  · obtain ⟨e, he⟩ := Vp.dvd_of_le _ _ hle
    refine ⟨τ₂, WittVector.constantCoeff w₂, e * WittVector.constantCoeff w₁, h2, by rw [map_mul, cT], ?_,
      Or.inl (hw₂.map _), ?_⟩
    · simp only [he, map_mul, cT]; ring
    · have hy : s₁ * w₂ - WittVector.teichmuller p e * w₁ * d₁ ∈ Ideal.span {ξ} := by
        refine hC ξ hξ τ₂ h2 _ ?_
        have : WittVector.teichmuller p τ₂ * (s₁ * w₂ - WittVector.teichmuller p e * w₁ * d₁) =
            s₁ * (WittVector.teichmuller p τ₂ * w₂) - WittVector.teichmuller p τ₁ * w₁ * d₁ := by
          rw [he, map_mul]; ring
        rw [this]; exact hE
      have := hX _ hy
      have e2 : WittVector.constantCoeff (s₁ * w₂ - WittVector.teichmuller p e * w₁ * d₁) =
          WittVector.constantCoeff s₁ * WittVector.constantCoeff w₂ -
            e * WittVector.constantCoeff w₁ * WittVector.constantCoeff d₁ := by
        simp only [map_sub, map_mul, cT]
      rwa [e2] at this
  · obtain ⟨e, he⟩ := Vp.dvd_of_le _ _ hle
    refine ⟨τ₁, e * WittVector.constantCoeff w₂, WittVector.constantCoeff w₁, h1, ?_, by rw [map_mul, cT],
      Or.inr (hw₁.map _), ?_⟩
    · simp only [he, map_mul, cT]; ring
    · have hy : WittVector.teichmuller p e * s₁ * w₂ - w₁ * d₁ ∈ Ideal.span {ξ} := by
        refine hC ξ hξ τ₁ h1 _ ?_
        have : WittVector.teichmuller p τ₁ * (WittVector.teichmuller p e * s₁ * w₂ - w₁ * d₁) =
            s₁ * (WittVector.teichmuller p τ₂ * w₂) - WittVector.teichmuller p τ₁ * w₁ * d₁ := by
          rw [he, map_mul]; ring
        rw [this]; exact hE
      have := hX _ hy
      have e2 : WittVector.constantCoeff (WittVector.teichmuller p e * s₁ * w₂ - w₁ * d₁) =
          WittVector.constantCoeff s₁ * (e * WittVector.constantCoeff w₂) -
            WittVector.constantCoeff w₁ * WittVector.constantCoeff d₁ := by
        simp only [map_sub, map_mul, cT]; ring
      rwa [e2] at this

section
variable {R : Type*} [CommRing R] (I : Ideal R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.mk_mul_eq_mk_mul_of_both_unmatched {X S S₁ D D₁ : R} (hS : Ideal.Quotient.mk I S = Ideal.Quotient.mk I S₁)
    (hD : Ideal.Quotient.mk I D = Ideal.Quotient.mk I D₁)
    (hE : Ideal.Quotient.mk I (S₁ * 1 - 1 * D₁) = 0) :
    Ideal.Quotient.mk I (X * D) = Ideal.Quotient.mk I (X * S) := by
  simp only [map_mul, map_sub, mul_one, one_mul] at hE ⊢
  rw [hS, hD, sub_eq_zero.1 hE]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.mk_mul_eq_mk_mul_of_left_matched {X la T T₁ S S₁ D D₁ : R} (hl : la * T = X)
    (hS : Ideal.Quotient.mk I S = Ideal.Quotient.mk I S₁) (hD : Ideal.Quotient.mk I D = Ideal.Quotient.mk I D₁)
    (hT : Ideal.Quotient.mk I T₁ = Ideal.Quotient.mk I T)
    (hE : Ideal.Quotient.mk I (S₁ * 1 - T₁ * D₁) = 0) :
    Ideal.Quotient.mk I (X * D) = Ideal.Quotient.mk I (la * S) := by
  rw [← hl]
  simp only [map_mul, map_sub, mul_one] at hE hT ⊢
  rw [hS, hD, sub_eq_zero.1 hE, hT]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.mk_mul_eq_mk_mul_of_right_matched {X la' T' S S₁ D D₁ : R} (hl : la' * T' = X)
    (hS : Ideal.Quotient.mk I S = Ideal.Quotient.mk I S₁) (hD : Ideal.Quotient.mk I D = Ideal.Quotient.mk I D₁)
    (hE : Ideal.Quotient.mk I (S₁ * T' - 1 * D₁) = 0) :
    Ideal.Quotient.mk I (la' * D) = Ideal.Quotient.mk I (X * S) := by
  rw [← hl]
  simp only [map_mul, map_sub, one_mul] at hE ⊢
  rw [hS, hD, ← sub_eq_zero.1 hE]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.mk_mul_sub_mul_eq_zero_of_mk_eq {a b c d A' C' D S : R} (ha : Ideal.Quotient.mk I a = Ideal.Quotient.mk I A')
    (hb : Ideal.Quotient.mk I b = Ideal.Quotient.mk I D) (hc : Ideal.Quotient.mk I c = Ideal.Quotient.mk I C')
    (hd : Ideal.Quotient.mk I d = Ideal.Quotient.mk I S)
    (h : Ideal.Quotient.mk I (A' * D) = Ideal.Quotient.mk I (C' * S)) :
    Ideal.Quotient.mk I (a * b - c * d) = 0 := by
  simp only [map_mul] at h
  simp only [map_sub, map_mul]
  rw [ha, hb, hc, hd, h, sub_self]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence
