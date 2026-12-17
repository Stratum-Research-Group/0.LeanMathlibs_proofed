import LargeCharacteristic.Stage.PhaseOneDefs
import LargeCharacteristic.Stage.GradedLocal

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

theorem levelShift_snoc_add_snoc (l m : Fin r → ℤ) (a b : ℤ) :
    (Fin.snoc l a : Fin (r + 1) → ℤ) + Fin.snoc m b = Fin.snoc (l + m) (a + b) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem levelShift_pi_single_last :
    (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) = Fin.snoc 0 1 := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [(Fin.castSucc_lt_last i).ne]

theorem levelShift_pi_single_castSucc (j : Fin r) :
    (Pi.single (Fin.castSucc j) 1 : Fin (r + 1) → ℤ) = Fin.snoc (Pi.single j 1) 0 := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [(Fin.castSucc_lt_last j).ne']
  · simp [Pi.single_apply, Fin.castSucc_inj]

def levelEmbed (e : Fin r → ℕ) : (Fin r → ℤ) →+ (Fin (r + 1) → ℤ) where
  toFun l := Fin.snoc l (∑ j, (e j : ℤ) * l j)
  map_zero' := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  map_add' a b := by
    rw [levelShift_snoc_add_snoc]
    congr 1
    simp [mul_add, Finset.sum_add_distrib]

def levelShift (e : Fin r → ℕ) (i : ℤ) (x : Laurent R r) : Laurent R (r + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (levelEmbed e) x * Laurent.monomial ((Fin.snoc (0 : Fin r → ℤ) (-i) : Fin (r + 1) → ℤ)) 1

theorem levelShift_monomial (e : Fin r → ℕ) (i : ℤ) (l : Fin r → ℤ) (a : R) :
    levelShift e i (Laurent.monomial l a) =
      Laurent.monomial (Fin.snoc l (∑ j, (e j : ℤ) * l j - i)) a := by
  simp only [levelShift, Laurent.monomial, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  change Fin.snoc l _ + (Fin.snoc (0 : Fin r → ℤ) (-i) : Fin (r + 1) → ℤ) = _
  rw [levelShift_snoc_add_snoc, add_zero, sub_eq_add_neg]

theorem levelShift_add (e : Fin r → ℕ) (i : ℤ) (x y : Laurent R r) :
    levelShift e i (x + y) = levelShift e i x + levelShift e i y := by
  rw [levelShift, levelShift, levelShift, map_add, add_mul]

theorem levelShift_sum {ι : Type*} (e : Fin r → ℕ) (i : ℤ) (s : Finset ι) (f : ι → Laurent R r) :
    levelShift e i (∑ t ∈ s, f t) = ∑ t ∈ s, levelShift e i (f t) := by
  simp [levelShift, Finset.sum_mul]

theorem levelShift_mul (e : Fin r → ℕ) (i i' : ℤ) (x y : Laurent R r) :
    levelShift e i x * levelShift e i' y = levelShift e (i + i') (x * y) := by
  simp only [levelShift, map_mul, Laurent.monomial]
  have : (AddMonoidAlgebra.single ((Fin.snoc (0 : Fin r → ℤ) (-i) : Fin (r + 1) → ℤ)) (1 : R) : Laurent R (r + 1)) *
      AddMonoidAlgebra.single ((Fin.snoc (0 : Fin r → ℤ) (-i') : Fin (r + 1) → ℤ)) 1 = AddMonoidAlgebra.single ((Fin.snoc (0 : Fin r → ℤ) (-(i + i')) : Fin (r + 1) → ℤ)) 1 := by
    rw [AddMonoidAlgebra.single_mul_single, levelShift_snoc_add_snoc, add_zero, mul_one, neg_add]
  rw [← this]
  ring

theorem levelShift_zero (e : Fin r → ℕ) (x : Laurent R r) :
    levelShift e 0 x = AddMonoidAlgebra.mapDomainAlgHom R R (levelEmbed e) x := by
  have : (Fin.snoc (0 : Fin r → ℤ) (-0 : ℤ) : Fin (r + 1) → ℤ) = 0 := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [levelShift, this, Laurent.monomial, ← AddMonoidAlgebra.one_def, mul_one]

def levelT (c : ℤ) : Laurent R (r + 1) :=
  Laurent.monomial (Fin.snoc (0 : Fin r → ℤ) c : Fin (r + 1) → ℤ) 1

theorem levelShift_mul_levelT (e : Fin r → ℕ) (i c : ℤ) (x : Laurent R r) :
    levelShift e i x * levelT c = levelShift e (i - c) x := by
  simp only [levelShift, levelT, Laurent.monomial, mul_assoc, AddMonoidAlgebra.single_mul_single,
    levelShift_snoc_add_snoc, add_zero, mul_one]
  congr 3
  ring

theorem levelT_mul_levelT (c c' : ℤ) :
    (levelT c : Laurent R (r + 1)) * levelT c' = levelT (c + c') := by
  simp [levelT, Laurent.monomial, AddMonoidAlgebra.single_mul_single, levelShift_snoc_add_snoc]

theorem levelT_zero : (levelT 0 : Laurent R (r + 1)) = 1 := by
  have : (Fin.snoc (0 : Fin r → ℤ) (0 : ℤ) : Fin (r + 1) → ℤ) = 0 := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [levelT, this, Laurent.monomial, ← AddMonoidAlgebra.one_def]

theorem levelT_one : (levelT 1 : Laurent R (r + 1)) = Laurent.tau (Fin.last r) := by
  rw [levelT, Laurent.tau, levelShift_pi_single_last]

theorem levelT_natCast_eq_pow (k : ℕ) :
    (levelT k : Laurent R (r + 1)) = Laurent.tau (Fin.last r) ^ k := by
  induction k with
  | zero => simpa using levelT_zero
  | succ k ih =>
    rw [pow_succ, ← ih, ← levelT_one, levelT_mul_levelT]
    push_cast
    rfl

end LargeCharacteristic

end
