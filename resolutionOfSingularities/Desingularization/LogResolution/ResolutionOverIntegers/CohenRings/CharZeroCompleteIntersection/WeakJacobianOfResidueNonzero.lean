import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianCondition
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
open Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

section
variable {A : Type u} [CommRing A]

theorem weakJacobianConditionAt_powerSeries_of_map_residue_ne_zero [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {ι : Type}
    (d : ι → IntDerivation (Polynomial A)) (d' : ι → IntDerivation (PowerSeries A))
    (hc : ∀ k (p : Polynomial A), (d' k).1 (p : PowerSeries A) = ((d k).1 p : PowerSeries A))
    (hW : WeakJacobianCondition d) (P : Ideal (PowerSeries A)) [P.IsPrime] (f : PowerSeries A) (hfP : f ∈ P)
    (hf : f.map (IsLocalRing.residue A) ≠ 0) : WeakJacobianConditionAt d' P := by
  classical
  intro x hx hd
  obtain ⟨g, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hf
  have hmod : ∀ y : PowerSeries A, y - ((y %ʷ f : A[X]) : PowerSeries A) ∈ P := by
    intro y
    have e := PowerSeries.eq_mul_weierstrassDiv_add_weierstrassMod y hf
    have : y - ((y %ʷ f : A[X]) : PowerSeries A) = f * (y /ʷ f) := by
      linear_combination e
    rw [this]; exact P.mul_mem_right _ hfP
  have hgP : ((g : A[X]) : PowerSeries A) ∈ P := by
    obtain ⟨u, hu⟩ := H.isUnit
    have : ((g : A[X]) : PowerSeries A) = f * ↑u⁻¹ := by
      rw [H.eq_mul, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]; exact P.mul_mem_right _ hfP
  have hx' : x = (g : PowerSeries A) * (h * (x /ʷ f)) + ((x %ʷ f : A[X]) : PowerSeries A) := by
    linear_combination PowerSeries.eq_mul_weierstrassDiv_add_weierstrassMod x hf + (x /ʷ f) * H.eq_mul
  generalize h * (x /ʷ f) = q at hx'
  generalize x %ʷ f = r at hx'
  set q₀ : A[X] := q %ʷ f
  set x₀ : A[X] := g * q₀ + r
  have hdiff : x - (x₀ : PowerSeries A) = (g : PowerSeries A) * (q - (q₀ : PowerSeries A)) := by
    rw [hx']; simp only [x₀, Polynomial.coe_add, Polynomial.coe_mul]; ring
  have hdiff2 : x - (x₀ : PowerSeries A) ∈ P ^ 2 := by
    rw [hdiff, pow_two]; exact Ideal.mul_mem_mul hgP (hmod q)
  have hx₀ : (x₀ : PowerSeries A) ∈ P := by
    have : (x₀ : PowerSeries A) = x - (x - (x₀ : PowerSeries A)) := by ring
    rw [this]; exact P.sub_mem hx (Ideal.pow_le_self two_ne_zero hdiff2)
  let c : A[X] →+* PowerSeries A := Polynomial.coeToPowerSeries.ringHom
  have hcA : ∀ p : A[X], c p = (p : PowerSeries A) := fun p => rfl
  let P₀ : Ideal A[X] := P.comap c
  have hx₀' : x₀ ∈ P₀ := by rw [Ideal.mem_comap, hcA]; exact hx₀
  have hd₀ : ∀ k, (d k).1 x₀ ∈ P₀ := by
    intro k
    rw [Ideal.mem_comap, hcA, ← hc]
    have : (d' k).1 (x₀ : PowerSeries A) = (d' k).1 x - (d' k).1 (x - (x₀ : PowerSeries A)) := by
      rw [map_sub]; ring
    rw [this]; exact P.sub_mem (hd k) (intDerivation_mem_of_mem_sq _ P hdiff2)
  obtain ⟨s, hs, hsx⟩ := hW P₀ x₀ hx₀' hd₀
  refine ⟨c s, fun h' => hs (by rw [Ideal.mem_comap]; exact h'), ?_⟩
  have hmap : Ideal.map c (P₀ ^ 2) ≤ P ^ 2 := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono Ideal.map_comap_le 2
  have h1 : c (s * x₀) ∈ P ^ 2 := hmap (Ideal.mem_map_of_mem c hsx)
  have : c s * x = c (s * x₀) + c s * (x - (x₀ : PowerSeries A)) := by
    rw [map_mul, hcA x₀]; ring
  rw [this]; exact (P ^ 2).add_mem h1 ((P ^ 2).mul_mem_left _ hdiff2)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition
