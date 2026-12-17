import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TwoVariableFunctionField
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization.TwoVariableExample
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

theorem isPBasisOfRing_algebraMap_of_isFractionRing {A L : Type*} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
    {p : ℕ} (hp : 0 < p) {d : ℕ} {t : Fin d → A} (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p (fun i => algebraMap A L (t i)) := by
  classical
  have hmono : ∀ α : Fin d → Fin p, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => algebraMap A L (t i)) α =
      algebraMap A L (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α) := by
    intro α; simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, map_prod, map_pow]
  intro f
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) f
  have hb0 : algebraMap A L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc, hcu⟩ := ht (a * b ^ (p - 1))
  have hsum : ∀ c' : (Fin d → Fin p) → L, ∑ α, c' α ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => algebraMap A L (t i)) α =
      ∑ α, c' α ^ p * algebraMap A L (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α) := fun c' => by simp_rw [hmono]
  have hex : algebraMap A L a / algebraMap A L b =
      ∑ α, (algebraMap A L (c α) / algebraMap A L b) ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => algebraMap A L (t i)) α := by
    rw [hsum]
    simp_rw [div_pow, div_mul_eq_mul_div, ← Finset.sum_div, ← map_pow, ← map_mul, ← map_sum, ← hc, map_mul, map_pow]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    field_simp
    ring
  refine ⟨fun α => algebraMap A L (c α) / algebraMap A L b, hex, fun c' hc' => ?_⟩
  obtain ⟨⟨m, hm⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A)
    (Finset.univ : Finset ((Fin d → Fin p) ⊕ (Fin d → Fin p)))
    (Sum.elim c' (fun α => algebraMap A L (c α) / algebraMap A L b))
  have hm0 : algebraMap A L m ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hm
  choose u hu using fun α => hint (Sum.inl α) (Finset.mem_univ _)
  choose w hw using fun α => hint (Sum.inr α) (Finset.mem_univ _)
  simp only [Sum.elim_inl, Sum.elim_inr, Algebra.smul_def] at hu hw
  have e1 : algebraMap A L (∑ α, u α ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α) =
      algebraMap A L (∑ α, w α ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α) := by
    simp only [map_sum, map_mul, map_pow, hu, hw, mul_pow, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hsum, ← hsum, ← hc', ← hex]
  have e2 := IsFractionRing.injective A L e1
  obtain ⟨c0, -, hu0⟩ := ht (∑ α, w α ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial t α)
  have huw : u = w := (hu0 u e2.symm).trans (hu0 w rfl).symm
  funext α
  have h1 := hu α
  have h2 := hw α
  rw [huw, h2] at h1
  exact (mul_left_cancel₀ hm0 h1).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization.TwoVariableExample
