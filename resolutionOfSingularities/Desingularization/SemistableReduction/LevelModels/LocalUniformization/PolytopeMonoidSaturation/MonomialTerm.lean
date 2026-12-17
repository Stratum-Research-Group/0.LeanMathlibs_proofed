import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidFaceQuotient
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem monomialTerm_mul (e : Fin r → Kˣ) (q q' : k × (Fin r → ℤ)) : monomialTerm e (q.1 * q'.1, q.2 + q'.2) = monomialTerm e q * monomialTerm e q' := by
  simp only [monomialTerm, map_mul, prod_zpow_add, Units.val_mul]; ring

theorem monomialTerm_const (e : Fin r → Kˣ) (c : k) : monomialTerm e (c, 0) = algebraMap k K c := by simp [monomialTerm]

theorem monomialTerm_eq_zero (e : Fin r → Kˣ) {q : k × (Fin r → ℤ)} (h : q.1 = 0) : monomialTerm e q = 0 := by simp [monomialTerm, h]

theorem monomialTerm_ne_zero (e : Fin r → Kˣ) {q : k × (Fin r → ℤ)} (h : q.1 ≠ 0) : monomialTerm e q ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).2 h) (Units.ne_zero _)

theorem monomialTerm_inv (e : Fin r → Kˣ) (q : k × (Fin r → ℤ)) : monomialTerm e (q.1⁻¹, -q.2) = (monomialTerm e q)⁻¹ := by
  simp only [monomialTerm, map_inv₀, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val, mul_inv]

theorem monomialTerm_div (e : Fin r → Kˣ) (q q' : k × (Fin r → ℤ)) : monomialTerm e (q.1 / q'.1, q.2 - q'.2) = monomialTerm e q / monomialTerm e q' := by
  rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, ← monomialTerm_inv]
  exact monomialTerm_mul e q (q'.1⁻¹, -q'.2)

theorem monomialTerm_pow (e : Fin r → Kˣ) (s : k × (Fin r → ℤ)) (n : ℕ) : monomialTerm e (s.1 ^ n, n • s.2) = monomialTerm e s ^ n := by
  simp only [monomialTerm, map_pow, prod_zpow_nsmul, Units.val_pow_eq_pow_val, mul_pow]

theorem monomialTerm_prod_zpow {r' : ℕ} (e : Fin r → Kˣ) (b : Fin r' → Fin r → ℤ) (q' : k × (Fin r' → ℤ)) :
    monomialTerm (fun j => ∏ i, e i ^ b j i) q' = monomialTerm e (q'.1, ∑ j, q'.2 j • b j) := by
  simp only [monomialTerm, prod_prod_zpow_zpow]

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
