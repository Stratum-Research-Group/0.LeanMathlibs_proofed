import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.AdicLiftingCharP

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ} {R : Type*} [CommRing R] [CharP R p]
  {t : Fin d → R}

theorem toExponents_zero : toExponents (0 : Fin d → Fin p) = 0 := by
  funext i; simp [toExponents]

theorem IsPBasis.frobenius_injective (ht : IsPBasis R p t) : Function.Injective (frobenius R p) := by
  intro x y hxy
  rw [frobenius_def, frobenius_def] at hxy
  have hx : ∀ z : R, z ^ p = ∑ α : Fin d → Fin p, (if α = 0 then z else 0) ^ p * monomial t (toExponents α) := by
    intro z
    rw [sum_eq_single (0 : Fin d → Fin p)]
    · simp [toExponents_zero, monomial_zero]
    · intro α _ hα; simp [hα, zero_pow hp.out.ne_zero]
    · simp
  have h := (ht (x ^ p)).unique (hx x) (hxy ▸ hx y)
  simpa using congrFun h 0

theorem IsPBasis.isFreePBasis (ht : IsPBasis R p t) : IsFreePBasis R p t := by
  refine ⟨fun r => (ht r).exists, fun a ha α => ?_⟩
  have h0 : (0 : R) = ∑ α, (0 : (Fin d → Fin p) → R) α ^ p * monomial t (toExponents α) := by
    simp [zero_pow hp.out.ne_zero]
  have := (ht 0).unique ha.symm h0
  rw [this]; simp [zero_pow hp.out.ne_zero]

theorem isPBasis_of_isFreePBasis (hF : Function.Injective (frobenius R p)) (ht : IsFreePBasis R p t) :
    IsPBasis R p t := by
  intro r
  obtain ⟨c, hc⟩ := ht.1 r
  refine ⟨c, hc, fun c' hc' => ?_⟩
  funext α
  have hs : ∑ β, (c' β - c β) ^ p * monomial t (toExponents β) = 0 := by
    simp_rw [sub_pow_char, sub_mul]
    rw [sum_sub_distrib, ← hc', ← hc, sub_self]
  have h := ht.2 _ hs α
  rw [sub_pow_char, sub_eq_zero] at h
  exact hF (by rw [frobenius_def, frobenius_def, h])

theorem isPBasis_iff : IsPBasis R p t ↔ Function.Injective (frobenius R p) ∧ IsFreePBasis R p t :=
  ⟨fun ht => ⟨ht.frobenius_injective, ht.isFreePBasis⟩, fun h => isPBasis_of_isFreePBasis h.1 h.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting
