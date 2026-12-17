import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentValuation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e (-a) = (unitMonomial e a)⁻¹ := by
  have h := unitMonomial_add e a (-a)
  rw [add_neg_cancel, unitMonomial_zero] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem unitMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  rw [sub_eq_add_neg, unitMonomial_add, unitMonomial_neg, div_eq_mul_inv]

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => simp [unitMonomial_zero]
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem unitMonomial_zsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℤ) (a : Fin r → ℤ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [natCast_zsmul, unitMonomial_nsmul, zpow_natCast]
  · rw [neg_smul, natCast_zsmul, unitMonomial_neg, unitMonomial_nsmul, zpow_neg, zpow_natCast]

theorem exists_eq_sub_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (x : Fin r → ℤ) : ∃ c₁ ∈ Q, ∃ c₂ ∈ Q, x = c₁ - c₂ := by
  have hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [hQ]; exact AddSubgroup.mem_top x
  refine AddSubgroup.closure_induction (p := fun x _ => ∃ c₁ ∈ Q, ∃ c₂ ∈ Q, x = c₁ - c₂)
    (fun x hx => ⟨x, hx, 0, Q.zero_mem, by simp⟩) ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩ ?_ ?_ hx
  · rintro x y - - ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, Q.add_mem ha hc, b + d, Q.add_mem hb hd, by abel⟩
  · rintro x - ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, by abel⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
