import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedCoordsRingHomExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

theorem MixedCoordinateUniqueness.eq_C_of_mem_subfieldClosure {K : Type u} [Field K] {σ : Type} (q : K →+* MvPowerSeries σ K) (S : Set K)
    (hS : ∀ x ∈ S, q x = C x) : ∀ x ∈ Subfield.closure S, q x = C x := by
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hS x hx
  | one => rw [map_one, map_one]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | neg a _ ha => rw [map_neg, map_neg, ha]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  | inv a _ ha =>
    by_cases h0 : a = 0
    · rw [h0, inv_zero, map_zero, map_zero]
    · have h1 : q a * q a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      have h2 : (C a : MvPowerSeries σ K) * C a⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      rw [ha] at h1
      calc q a⁻¹ = (C a⁻¹ * C a) * q a⁻¹ := by rw [mul_comm (C a⁻¹), h2, one_mul]
        _ = C a⁻¹ * (C a * q a⁻¹) := by ring
        _ = C a⁻¹ := by rw [h1, mul_one]

theorem ringHomToPowerSeriesUniqueOnPBasis (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : RingHomToPowerSeriesUniqueOnPBasis k := by
  intro K _ _ r Co hC σ _ τ τ' h0 h0' hxy
  obtain ⟨hp, _⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k (Desingularization.LogResolution.FFiniteCharPos.pos (k := k))
  have : Fact (ringExpChar k).Prime := ⟨hp⟩
  have : CharP K (ringExpChar k) := charP_of_injective_algebraMap (algebraMap k K).injective _
  exact MixedCoordinateUniqueness.ringHom_eq_of_isPBasisOfRing Co.finCoords hC τ τ' h0 h0' (fun i => hxy _)

theorem existsMixedPresentation (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : ExistsMixedPresentation k := by
  intro K _ _ r Co T hC hT
  classical
  let e : Fin Co.m ⊕ Fin Co.e ≃ Fin (Co.m + Co.e) := finSumFinEquiv
  let w : (Fin r ⊕ Fin Co.m ⊕ Fin Co.e) → MvPowerSeries (Fin (Co.m + Co.e)) K :=
    Sum.elim (fun i => C (Co.X i))
      (Sum.elim (fun a => C (Co.θ a) + C T * X (e (Sum.inl a)))
        (fun b => C (Co.ω b) + X (e (Sum.inr b))))
  have hw : ∀ j, constantCoeff (w j) = Co.allCoords j := by
    rintro (i | a | b) <;> simp [w, MixedCoordinates.allCoords]
  obtain ⟨q, hq0, hqx⟩ := MixedCoordinateUniqueness.exists_ringHom_of_mixedCoordsIsPBasis Co hC w hw
  have hfix : q T = C T := by
    refine MixedCoordinateUniqueness.eq_C_of_mem_subfieldClosure q (Set.range Co.X) ?_ T hT
    rintro _ ⟨i, rfl⟩
    exact hqx (Sum.inl i)
  refine ⟨{ N := Co.m + Co.e, τ := Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) q, id0 := hq0, T := T, ε := fun _ => false, apply_radius := hfix }, rfl, fun _ => rfl, e, fun i => hqx (Sum.inl i),
    fun a => hqx (Sum.inr (Sum.inl a)), fun b => hqx (Sum.inr (Sum.inr b))⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
