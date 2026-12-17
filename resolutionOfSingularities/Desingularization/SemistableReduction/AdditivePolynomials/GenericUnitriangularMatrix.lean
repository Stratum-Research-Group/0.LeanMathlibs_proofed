import Desingularization.SemistableReduction.AdditivePolynomials.UnipotentTowers

open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.GenericUnitriangularMatrix

def BelowDiag (m : ℕ) : Type := {z : Fin m × Fin m // z.2 < z.1}

def diagonalDistanceRank {m : ℕ} (z : BelowDiag m) : ℕ := ((z.1.1 : ℕ) - z.1.2) * m + z.1.2

theorem diagonalDistanceRank_lt {m : ℕ} {z w : BelowDiag m} (h : (z.1.1 : ℕ) - z.1.2 < (w.1.1 : ℕ) - w.1.2) :
    diagonalDistanceRank z < diagonalDistanceRank w := by
  unfold diagonalDistanceRank
  have hl : (z.1.2 : ℕ) < m := z.1.2.2
  calc ((z.1.1 : ℕ) - z.1.2) * m + z.1.2 < ((z.1.1 : ℕ) - z.1.2) * m + m := by omega
    _ = ((z.1.1 : ℕ) - z.1.2 + 1) * m := by ring
    _ ≤ ((w.1.1 : ℕ) - w.1.2) * m := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

theorem eq_and_eq_of_mul_add_eq {m d1 d2 l1 l2 : ℕ} (h1 : l1 < m) (h2 : l2 < m) (h : d1 * m + l1 = d2 * m + l2) :
    d1 = d2 ∧ l1 = l2 := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h1
  have e1 : l1 = l2 := by
    have := congrArg (· % m) h
    rwa [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2] at this
  subst e1
  exact ⟨Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h), rfl⟩

theorem diagonalDistanceRank_injective (m : ℕ) : Function.Injective (diagonalDistanceRank (m := m)) := by
  rintro ⟨⟨a, l⟩, hz⟩ ⟨⟨a', l'⟩, hw⟩ h
  have hz' : (l : ℕ) < a := hz
  have hw' : (l' : ℕ) < a' := hw
  obtain ⟨e1, e2⟩ : (a : ℕ) - l = (a' : ℕ) - l' ∧ (l : ℕ) = l' := eq_and_eq_of_mul_add_eq l.2 l'.2 h
  show (⟨(a, l), hz⟩ : {z : Fin m × Fin m // z.2 < z.1}) = ⟨(a', l'), hw⟩
  have ea : a = a' := Fin.ext (by omega)
  have el : l = l' := Fin.ext e2
  subst ea el
  rfl

def BelowDiag.ofLt {m : ℕ} (a l : Fin m) (h : l < a) : BelowDiag m := ⟨(a, l), h⟩

instance instLinearOrderBelowDiag (m : ℕ) : LinearOrder (BelowDiag m) := LinearOrder.lift' diagonalDistanceRank (diagonalDistanceRank_injective m)

instance instFintypeBelowDiag (m : ℕ) : Fintype (BelowDiag m) :=
  inferInstanceAs (Fintype {z : Fin m × Fin m // z.2 < z.1})

noncomputable def numBelowDiag (m : ℕ) : ℕ := Fintype.card (BelowDiag m)

noncomputable def strictLowerPositionOrderIso (m : ℕ) : Fin (numBelowDiag m) ≃o BelowDiag m := Fintype.orderIsoFinOfCardEq (BelowDiag m) rfl

theorem strictLowerPositionOrderIso_symm_lt {m : ℕ} {z w : BelowDiag m} (h : (z.1.1 : ℕ) - z.1.2 < (w.1.1 : ℕ) - w.1.2) :
    (strictLowerPositionOrderIso m).symm z < (strictLowerPositionOrderIso m).symm w := by
  rw [OrderIso.lt_iff_lt]
  exact diagonalDistanceRank_lt h

section
variable {m : ℕ} {R : Type u} [CommRing R]

theorem isUnitriangular_map {S : Type u} [CommRing S] (f : R → S) (f0 : f 0 = 0) (f1 : f 1 = 1)
    {M : Matrix (Fin m) (Fin m) R} (hM : IsUnitriangular M) : IsUnitriangular (M.map f) :=
  ⟨fun a => by rw [Matrix.map_apply, hM.1, f1], fun a l h => by rw [Matrix.map_apply, hM.2 a l h, f0]⟩

theorem isUnitriangular_one : IsUnitriangular (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨fun a => Matrix.one_apply_eq a, fun _ _ h => Matrix.one_apply_ne (ne_of_lt h)⟩

theorem isUnitriangular_mul {A B : Matrix (Fin m) (Fin m) R} (hA : IsUnitriangular A) (hB : IsUnitriangular B) : IsUnitriangular (A * B) := by
  constructor
  · intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hA.1, hB.1, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hB.2 k a h, mul_zero]
      · rw [hA.2 a k h, zero_mul]
    · simp
  · intro a l hal
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge a k with h | h
    · rw [hA.2 a k h, zero_mul]
    · rw [hB.2 k l (lt_of_le_of_lt h hal), mul_zero]

theorem mul_apply_eq_add_of_isUnitriangular {A B : Matrix (Fin m) (Fin m) R} (hA : IsUnitriangular A) (hB : IsUnitriangular B) {a l : Fin m}
    (hla : l < a) (h0 : ∀ k, l < k → k < a → A a k = 0) : (A * B) a l = A a l + B a l := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add l a (ne_of_lt hla)]
  · rw [hB.1, hA.1, mul_one, one_mul]
  · rintro k ⟨hkl, hka⟩
    rcases lt_or_gt_of_ne hkl with h | h
    · rw [hB.2 k l h, mul_zero]
    · rcases lt_or_gt_of_ne hka with h' | h'
      · rw [h0 k h h', zero_mul]
      · rw [hA.2 a k h', zero_mul]

theorem isUnitriangular_inv {A : Matrix (Fin m) (Fin m) R} (hA : IsUnitriangular A) : IsUnitriangular A⁻¹ ∧ A * A⁻¹ = 1 := by
  have hlt : A.BlockTriangular OrderDual.toDual := fun i j h => hA.2 i j h
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A hlt]
    simp [hA.1]
  have hu : IsUnit A.det := hdet ▸ isUnit_one
  have hmul := Matrix.mul_nonsing_inv A hu
  let _ := Matrix.invertibleOfIsUnitDet A hu
  have hN : A⁻¹.BlockTriangular OrderDual.toDual :=
    Matrix.blockTriangular_inv_of_blockTriangular hlt
  refine ⟨⟨fun a => ?_, fun a l h => hN h⟩, hmul⟩
  have := congrFun (congrFun hmul a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single a] at this
  · rwa [hA.1, one_mul] at this
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hN h, mul_zero]
    · rw [hA.2 a k h, zero_mul]
  · simp

end

section
variable (κ : Type u) [Field κ] (m : ℕ)

noncomputable def genericUnitriangularMatrix : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (numBelowDiag m)) κ) := fun a l =>
  if h : l < a then X ((strictLowerPositionOrderIso m).symm (BelowDiag.ofLt a l h)) else if a = l then 1 else 0

noncomputable def strictLowerEntryVars : Fin (numBelowDiag m) → MvPolynomial (Fin m × Fin m) κ := fun i => X ((strictLowerPositionOrderIso m) i).1

variable {κ m}

noncomputable def strictLowerCoords {R : Type u} (M : Matrix (Fin m) (Fin m) R) : Fin (numBelowDiag m) → R :=
  fun i => M ((strictLowerPositionOrderIso m) i).1.1 ((strictLowerPositionOrderIso m) i).1.2

theorem genericUnitriangularMatrix_eq_X_of_gt {a l : Fin m} (h : l < a) : genericUnitriangularMatrix κ m a l = X ((strictLowerPositionOrderIso m).symm (BelowDiag.ofLt a l h)) :=
  dif_pos h

theorem genericUnitriangularMatrix_apply_self (a : Fin m) : genericUnitriangularMatrix κ m a a = 1 := by
  unfold genericUnitriangularMatrix; rw [dif_neg (lt_irrefl a), if_pos rfl]

theorem genericUnitriangularMatrix_eq_zero_of_lt {a l : Fin m} (h : a < l) : genericUnitriangularMatrix κ m a l = 0 := by
  unfold genericUnitriangularMatrix; rw [dif_neg (not_lt.mpr h.le), if_neg (ne_of_lt h)]

theorem genericUnitriangularMatrix_strictLowerPositionOrderIso (i : Fin (numBelowDiag m)) : genericUnitriangularMatrix κ m ((strictLowerPositionOrderIso m) i).1.1 ((strictLowerPositionOrderIso m) i).1.2 = X i := by
  rw [genericUnitriangularMatrix_eq_X_of_gt ((strictLowerPositionOrderIso m) i).2]
  have e : BelowDiag.ofLt ((strictLowerPositionOrderIso m) i).1.1 ((strictLowerPositionOrderIso m) i).1.2 ((strictLowerPositionOrderIso m) i).2 = (strictLowerPositionOrderIso m) i := rfl
  rw [e, OrderIso.symm_apply_apply]

theorem isUnitriangular_genericUnitriangularMatrix : IsUnitriangular (genericUnitriangularMatrix κ m) := ⟨genericUnitriangularMatrix_apply_self, fun _ _ h => genericUnitriangularMatrix_eq_zero_of_lt h⟩

variable {R : Type u} [CommRing R] [Algebra κ R]

theorem isUnitriangular_genericUnitriangularMatrix_map_aeval (x : Fin (numBelowDiag m) → R) : IsUnitriangular ((genericUnitriangularMatrix κ m).map (aeval x)) :=
  isUnitriangular_map _ (map_zero _) (map_one _) isUnitriangular_genericUnitriangularMatrix

theorem genericUnitriangularMatrix_map_aeval_strictLowerCoords {M : Matrix (Fin m) (Fin m) R} (hM : IsUnitriangular M) :
    (genericUnitriangularMatrix κ m).map (aeval (strictLowerCoords M)) = M := by
  ext a l
  rw [Matrix.map_apply]
  rcases lt_trichotomy l a with h | h | h
  · rw [genericUnitriangularMatrix_eq_X_of_gt h, aeval_X]; unfold strictLowerCoords; rw [OrderIso.apply_symm_apply]; rfl
  · subst h; rw [genericUnitriangularMatrix_apply_self, map_one, hM.1]
  · rw [genericUnitriangularMatrix_eq_zero_of_lt h, map_zero, hM.2 a l h]

theorem strictLowerCoords_map_aeval (x : Fin (numBelowDiag m) → R) : strictLowerCoords ((genericUnitriangularMatrix κ m).map (aeval x)) = x :=
  funext fun i => by unfold strictLowerCoords; rw [Matrix.map_apply, genericUnitriangularMatrix_strictLowerPositionOrderIso, aeval_X]

theorem strictLowerCoords_map_aeval_mul (x : Fin (numBelowDiag m) → R) {B : Matrix (Fin m) (Fin m) R} (hB : IsUnitriangular B) (j : Fin (numBelowDiag m))
    (h0 : ∀ j' < j, x j' = 0) : strictLowerCoords ((genericUnitriangularMatrix κ m).map (aeval x) * B) j = x j + strictLowerCoords B j := by
  unfold strictLowerCoords
  rw [mul_apply_eq_add_of_isUnitriangular (isUnitriangular_genericUnitriangularMatrix_map_aeval x) hB ((strictLowerPositionOrderIso m) j).2]
  · rw [Matrix.map_apply, genericUnitriangularMatrix_strictLowerPositionOrderIso, aeval_X]
  · intro k hlk hka
    rw [Matrix.map_apply, genericUnitriangularMatrix_eq_X_of_gt hka, aeval_X]
    apply h0
    have h1 := Fin.lt_def.mp hlk
    have h2 := Fin.lt_def.mp hka
    have : (strictLowerPositionOrderIso m).symm (BelowDiag.ofLt ((strictLowerPositionOrderIso m) j).1.1 k hka) < (strictLowerPositionOrderIso m).symm ((strictLowerPositionOrderIso m) j) :=
      strictLowerPositionOrderIso_symm_lt (show (((strictLowerPositionOrderIso m) j).1.1 : ℕ) - (k : ℕ) < (((strictLowerPositionOrderIso m) j).1.1 : ℕ) - (((strictLowerPositionOrderIso m) j).1.2 : ℕ) by
        omega)
    rwa [OrderIso.symm_apply_apply] at this

end

section
variable (κ : Type u) [Field κ] (m : ℕ)

noncomputable def unitriangularTower : UnipotentTower κ m (numBelowDiag m) where
  S := genericUnitriangularMatrix κ m
  ξ := strictLowerEntryVars κ m
  ut := isUnitriangular_genericUnitriangularMatrix
  zero := by
    have e : (0 : Fin (numBelowDiag m) → κ) = strictLowerCoords (1 : Matrix (Fin m) (Fin m) κ) := funext fun i => by
      unfold strictLowerCoords; rw [Matrix.one_apply_ne (ne_of_gt ((strictLowerPositionOrderIso m) i).2)]; rfl
    rw [e]; exact genericUnitriangularMatrix_map_aeval_strictLowerCoords isUnitriangular_one
  retr i := by
    unfold strictLowerEntryVars entries; rw [aeval_X]; exact genericUnitriangularMatrix_strictLowerPositionOrderIso i
  mul R _ _ x x' := by
    refine ⟨strictLowerCoords ((genericUnitriangularMatrix κ m).map (aeval x) * (genericUnitriangularMatrix κ m).map (aeval x')),
      (genericUnitriangularMatrix_map_aeval_strictLowerCoords (isUnitriangular_mul (isUnitriangular_genericUnitriangularMatrix_map_aeval x) (isUnitriangular_genericUnitriangularMatrix_map_aeval x'))).symm,
      fun i hi => ⟨fun l hl => ?_, ?_⟩⟩
    · rw [strictLowerCoords_map_aeval_mul x (isUnitriangular_genericUnitriangularMatrix_map_aeval x') l (fun j' hj' => (hi j' (hj'.trans hl)).1), strictLowerCoords_map_aeval,
        (hi l hl).1, (hi l hl).2, add_zero]
    · rw [strictLowerCoords_map_aeval_mul x (isUnitriangular_genericUnitriangularMatrix_map_aeval x') i (fun j' hj' => (hi j' hj').1), strictLowerCoords_map_aeval]
  inv R _ _ x := by
    obtain ⟨hN, hmul⟩ := isUnitriangular_inv (isUnitriangular_genericUnitriangularMatrix_map_aeval (κ := κ) x)
    refine ⟨strictLowerCoords ((genericUnitriangularMatrix κ m).map (aeval x))⁻¹, by rw [genericUnitriangularMatrix_map_aeval_strictLowerCoords hN]; exact hmul,
      fun i hi l hl => ?_⟩
    have := strictLowerCoords_map_aeval_mul (κ := κ) x hN l (fun j' hj' => hi j' (hj'.trans hl))
    rw [hmul, hi l hl, zero_add] at this
    rw [← this]; unfold strictLowerCoords; exact Matrix.one_apply_ne (ne_of_gt ((strictLowerPositionOrderIso m) l).2)

theorem points_unitriangularTower (R : Type u) [CommRing R] [Algebra κ R] :
    (unitriangularTower κ m).points R = {g | IsUnitriangular g} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩; exact isUnitriangular_genericUnitriangularMatrix_map_aeval x
  · intro hg; exact ⟨strictLowerCoords g, genericUnitriangularMatrix_map_aeval_strictLowerCoords hg⟩

end

end Desingularization.SemistableReduction.AdditivePolynomials.GenericUnitriangularMatrix
