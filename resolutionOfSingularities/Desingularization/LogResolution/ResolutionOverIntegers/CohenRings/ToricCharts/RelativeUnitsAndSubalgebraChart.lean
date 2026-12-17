import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AwayInclusions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.WeightOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_pow (R : Subalgebra Λ K) {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul R ih ha

theorem isUnitIn_zpow (R : Subalgebra Λ K) {a : K} (ha : IsUnitIn R a) (n : ℤ) : IsUnitIn R (a ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]; exact isUnitIn_pow R ha m
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv R (isUnitIn_pow R ha m)

theorem isUnitIn_unitMonomial_sum (R : Subalgebra Λ K) {r f : ℕ} (e : Fin r → Kˣ) (g : Fin f → (Fin r → ℤ))
    (hg : ∀ i, IsUnitIn R (unitMonomial e (g i))) (c : Fin f → ℤ) : IsUnitIn R (unitMonomial e (∑ i, c i • g i)) := by
  have h : unitMonomial e (∑ i, c i • g i) = ∏ i, unitMonomial e (g i) ^ c i := by
    unfold unitMonomial
    rw [prod_zpow_sum, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod_zpow_smul, Units.val_zpow_eq_zpow_val]
  rw [h]
  refine Finset.prod_induction _ (fun z => IsUnitIn R z) (fun a b ha hb => isUnitIn_mul R ha hb)
    ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩ (fun i _ => isUnitIn_zpow R (hg i) (c i))

theorem exists_subalgebraToricChart_of_eq (p : ℕ) {A₁ A₂ : Subalgebra Λ K} (h : A₁ = A₂) {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α : Fin r → ℤ} {y : Fin c → K} (T : SubalgebraToricChart p A₁ Q e α) (hT : ∀ i, ∃ j, T.y j = y i) :
    ∃ T' : SubalgebraToricChart p A₂ Q e α, ∀ i, ∃ j, T'.y j = y i := by
  subst h
  exact ⟨T, hT⟩

end

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
