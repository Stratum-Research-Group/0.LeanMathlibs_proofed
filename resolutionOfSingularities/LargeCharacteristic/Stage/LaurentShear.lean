import LargeCharacteristic.Stage.Basic

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

def laurentShear_degree (e : Fin r → ℕ) : (Fin (r + 1) → ℤ) →+ ℤ where
  toFun v := v (Fin.last r) - ∑ j, (e j : ℤ) * v (Fin.castSucc j)
  map_zero' := by simp
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring

def laurentShear_char (e : Fin r → ℕ) : Multiplicative (Fin (r + 1) → ℤ) →* Laurent (Laurent R r) 1 where
  toFun v := AddMonoidAlgebra.single (fun _ => laurentShear_degree e v.toAdd)
    (AddMonoidAlgebra.single (fun j => v.toAdd (Fin.castSucc j)) 1)
  map_one' := by
    simp only [toAdd_one, map_zero]
    rfl
  map_mul' v w := by
    simp only [toAdd_mul, map_add, Pi.add_apply, AddMonoidAlgebra.single_mul_single, mul_one]
    rfl

def laurentShear (e : Fin r → ℕ) : Laurent R (r + 1) →ₐ[R] Laurent (Laurent R r) 1 :=
  AddMonoidAlgebra.lift R (Laurent (Laurent R r) 1) (Fin (r + 1) → ℤ) (laurentShear_char e)

theorem laurentShear_single (e : Fin r → ℕ) (v : Fin (r + 1) → ℤ) (a : R) :
    laurentShear e (AddMonoidAlgebra.single v a) =
      AddMonoidAlgebra.single (fun _ => laurentShear_degree e v)
        (AddMonoidAlgebra.single (fun j => v (Fin.castSucc j)) a) := by
  rw [laurentShear, AddMonoidAlgebra.lift_single]
  simp only [laurentShear_char, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem laurentShear_coeff_coeff (e : Fin r → ℕ) (x : Laurent R (r + 1)) (k : Fin 1 → ℤ) (l : Fin r → ℤ) :
    ((laurentShear e x).coeff k).coeff l = x.coeff (Fin.snoc l (k 0 + ∑ j, (e j : ℤ) * l j)) := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v a =>
    rw [laurentShear_single]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hv : v = Fin.snoc l (k 0 + ∑ j, (e j : ℤ) * l j)
    · subst hv
      have h1 : (fun _ : Fin 1 => laurentShear_degree e (Fin.snoc l (k 0 + ∑ j, (e j : ℤ) * l j) : Fin (r + 1) → ℤ)) = k := by
        funext i
        rw [Subsingleton.elim i 0]
        simp [laurentShear_degree]
      have h2 : (fun j => (Fin.snoc l (k 0 + ∑ j, (e j : ℤ) * l j) : Fin (r + 1) → ℤ) (Fin.castSucc j)) = l := by
        funext j; simp
      simp [h1, h2]
    · rw [if_neg hv]
      split_ifs with h1
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
        intro h2
        apply hv
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have := congrFun h1 0
          simp only [laurentShear_degree, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
          simp only [Fin.snoc_last]
          subst h2
          simp only at this ⊢
          linarith
        · simp only [Fin.snoc_castSucc]
          exact congrFun h2 j
      · rfl

theorem laurentShear_injective (e : Fin r → ℕ) :
    Function.Injective (laurentShear (R := R) e) := by
  intro x y h
  rw [← AddMonoidAlgebra.coeff_inj]
  ext v
  have key := fun x : Laurent R (r + 1) => laurentShear_coeff_coeff e x
    (fun _ => laurentShear_degree e v) (fun j => v (Fin.castSucc j))
  have hv : (Fin.snoc (fun j => v (Fin.castSucc j))
      ((fun _ : Fin 1 => laurentShear_degree e v) 0 + ∑ j, (e j : ℤ) * v (Fin.castSucc j)) : Fin (r + 1) → ℤ) = v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [laurentShear_degree]
    · simp
  have := key x
  rw [h, key y, hv] at this
  exact this.symm

end LargeCharacteristic

end
