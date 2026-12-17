import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {K : Type u} [Field K]

theorem unitMonomial_add {n : ℕ} (e : Fin n → Kˣ) (a b : Fin n → ℤ) :
    unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  simp [zpow_add]

theorem unitMonomial_zero {n : ℕ} (e : Fin n → Kˣ) : unitMonomial e 0 = 1 := by
  simp [unitMonomial, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial]

theorem unitMonomial_ne_zero {n : ℕ} (e : Fin n → Kˣ) (a : Fin n → ℤ) : unitMonomial e a ≠ 0 := Units.ne_zero _

theorem unitMonomial_neg {n : ℕ} (e : Fin n → Kˣ) (a : Fin n → ℤ) : unitMonomial e (-a) = (unitMonomial e a)⁻¹ := by
  have h := unitMonomial_add e a (-a)
  rw [add_neg_cancel, unitMonomial_zero] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem unitMonomial_sub {n : ℕ} (e : Fin n → Kˣ) (a b : Fin n → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  rw [sub_eq_add_neg, unitMonomial_add, unitMonomial_neg, div_eq_mul_inv]

theorem unitMonomial_nsmul {n : ℕ} (e : Fin n → Kˣ) (m : ℕ) (a : Fin n → ℤ) : unitMonomial e (m • a) = unitMonomial e a ^ m := by
  induction m with
  | zero => simp [unitMonomial_zero]
  | succ m ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

noncomputable def laurentMonomialHom {n : ℕ} (e : Fin n → Kˣ) : Multiplicative (Fin n → ℤ) →* K where
  toFun a := unitMonomial e (Multiplicative.toAdd a)
  map_one' := unitMonomial_zero e
  map_mul' a b := unitMonomial_add e _ _

end

theorem unitMonomial_append {K K' : Type u} [Field K] [Field K'] (f : K →+* K') {r l : ℕ} (e : Fin r → Kˣ)
    (t : Fin l → K'ˣ) (a : Fin r → ℤ) (d : Fin l → ℤ) :
    unitMonomial (Fin.append (fun i => Units.map (f : K →* K') (e i)) t) (Fin.append a d) = f (unitMonomial e a) * unitMonomial t d := by
  unfold unitMonomial
  simp [Units.coe_prod, Units.val_zpow_eq_zpow_val, Fin.prod_univ_add, map_prod, map_zpow₀]

def appendZeroAddHom (r l : ℕ) : (Fin r → ℤ) →+ (Fin (r + l) → ℤ) where
  toFun a := Fin.append a 0
  map_zero' := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_add' a b := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem appendZeroAddHom_apply {r l : ℕ} (a : Fin r → ℤ) : appendZeroAddHom r l a = Fin.append a 0 := rfl

section
variable {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin (r + l) → ℤ)}

def appendZeroSubmonoidHom (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') : Q →+ Q' where
  toFun q := ⟨Fin.append (q : Fin r → ℤ) 0, hQ q q.2⟩
  map_zero' := Subtype.ext (appendZeroAddHom r l).map_zero
  map_add' a b := Subtype.ext ((appendZeroAddHom r l).map_add a b)

@[simp] theorem coe_appendZeroSubmonoidHom_apply (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (q : Q) :
    ((appendZeroSubmonoidHom hQ q : Q') : Fin (r + l) → ℤ) = Fin.append (q : Fin r → ℤ) 0 := rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
