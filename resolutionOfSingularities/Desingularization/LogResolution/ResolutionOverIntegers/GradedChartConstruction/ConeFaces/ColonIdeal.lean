import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant
universe u

namespace UnitMonomials

theorem unitMonomial_add {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => by rw [Pi.add_apply, zpow_add])

theorem unitMonomial_nsmul {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (N : ℕ) :
    unitMonomial e (N • a) = unitMonomial e a ^ N := by
  induction N with
  | zero =>
    unfold unitMonomial; simp
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem unitMonomial_ne_zero {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 :=
  Units.ne_zero _

def unitSubgroup {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] (L : Subalgebra k K') : Subgroup K'ˣ where
  carrier := {u | (u : K') ∈ L ∧ ((u⁻¹ : K'ˣ) : K') ∈ L}
  mul_mem' {a b} ha hb := ⟨by rw [Units.val_mul]; exact L.mul_mem ha.1 hb.1,
    by rw [mul_inv_rev, Units.val_mul]; exact L.mul_mem hb.2 ha.2⟩
  one_mem' := ⟨by rw [Units.val_one]; exact L.one_mem, by rw [inv_one, Units.val_one]; exact L.one_mem⟩
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

def colonIdeal {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] (B : Subalgebra k K') (x : K') : Ideal B where
  carrier := {a | (a : K') * x ∈ B}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at *; rw [add_mul]; exact B.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at *; rw [mul_assoc]; exact B.mul_mem c.2 ha

theorem sub_single_mem_nonnegOrthant_of_isInterior {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : Q = nonnegOrthant r) (α : Fin r → ℤ) (h : IsInterior Q α)
    (i : Fin r) : α - Pi.single i 1 ∈ nonnegOrthant r := by
  subst hQ
  have h0 : ∀ j, 0 ≤ α j := h.1
  obtain ⟨n, hn⟩ := h.2 (Pi.single i 1) (fun j => by
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj])
  have hni := hn i
  rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at hni
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.sub_apply, Pi.single_eq_same]
    have := h0 j
    by_contra hc
    have h00 : α j = 0 := by omega
    rw [h00, mul_zero] at hni
    omega
  · simp [hj, h0 j]

end UnitMonomials
end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
