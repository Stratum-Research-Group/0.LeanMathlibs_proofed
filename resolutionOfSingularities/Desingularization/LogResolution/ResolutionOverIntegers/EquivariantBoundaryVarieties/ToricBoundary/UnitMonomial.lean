import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPointIdealDescent
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {L : Type u} [Field L] {r : ℕ}

def unitMonomial (e : Fin r → Lˣ) (a : Fin r → ℤ) : Lˣ := ∏ i, e i ^ a i

theorem unitMonomial_add (e : Fin r → Lˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp only [unitMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_nsmul (e : Fin r → Lˣ) (n : ℕ) (a : Fin r → ℤ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  unfold unitMonomial
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

theorem unitMonomial_single (e : Fin r → Lˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = e i := by
  unfold unitMonomial
  rw [Finset.prod_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one]

theorem unitMonomial_mul (e v : Fin r → Lˣ) (a : Fin r → ℤ) :
    unitMonomial (fun i => e i * v i) a = unitMonomial e a * unitMonomial v a := by
  simp only [unitMonomial, mul_zpow, Finset.prod_mul_distrib]

theorem map_unitMonomial {K : Type u} [Field K] (f : K →+* L) (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    Units.map (f : K →* L) (unitMonomial e a) = unitMonomial (fun i => Units.map (f : K →* L) (e i)) a := by
  simp only [unitMonomial, map_prod, map_zpow]

theorem exists_sub_eq_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)}
    (h : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (x : Fin r → ℤ) : ∃ a ∈ Q, ∃ b ∈ Q, x = a - b := by
  have hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [h]; trivial
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact ⟨y, hy, 0, Q.zero_mem, by rw [sub_zero]⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by rw [sub_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨c, hc, d, hd, rfl⟩ := hz
    exact ⟨a + c, Q.add_mem ha hc, b + d, Q.add_mem hb hd, by abel⟩
  | neg y _ hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    exact ⟨b, hb, a, ha, by abel⟩

end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

def unitsSubgroup (O : Subalgebra k L) : Subgroup Lˣ where
  carrier := {u | (u : L) ∈ O ∧ ((u⁻¹ : Lˣ) : L) ∈ O}
  mul_mem' := fun ha hb => ⟨by rw [Units.val_mul]; exact O.mul_mem ha.1 hb.1,
    by rw [mul_inv_rev, Units.val_mul]; exact O.mul_mem hb.2 ha.2⟩
  one_mem' := ⟨by rw [Units.val_one]; exact O.one_mem, by rw [inv_one, Units.val_one]; exact O.one_mem⟩
  inv_mem' := fun ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_of_mem_unitsSubgroup {O : Subalgebra k L} {u : Lˣ} (h : u ∈ unitsSubgroup O) : IsUnitIn O (u : L) :=
  ⟨h.1, u.ne_zero, by rw [← Units.val_inv_eq_inv_val]; exact h.2⟩

theorem unitMonomial_mem_unitsSubgroup {O : Subalgebra k L} {r : ℕ} (v : Fin r → Lˣ) (hv : ∀ i, v i ∈ unitsSubgroup O)
    (a : Fin r → ℤ) : unitMonomial v a ∈ unitsSubgroup O :=
  Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (hv i) _

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
