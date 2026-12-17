import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundGroupStructures
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.SubstitutionMatrix

def Projection (m : ℕ) : Type := {z : Fin m × Fin m // z.2 < z.1}

def sortKey {m : ℕ} (z : Projection m) : ℕ := ((z.1.1 : ℕ) - z.1.2) * m + z.1.2

theorem lt {m : ℕ} {z w : Projection m} (h : (z.1.1 : ℕ) - z.1.2 < (w.1.1 : ℕ) - w.1.2) :
    sortKey z < sortKey w := by
  unfold sortKey
  have hl : (z.1.2 : ℕ) < m := z.1.2.2
  calc ((z.1.1 : ℕ) - z.1.2) * m + z.1.2 < ((z.1.1 : ℕ) - z.1.2) * m + m := by omega
    _ = ((z.1.1 : ℕ) - z.1.2 + 1) * m := by ring
    _ ≤ ((w.1.1 : ℕ) - w.1.2) * m := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

theorem eq_natCast {m d1 d2 l1 l2 : ℕ} (h1 : l1 < m) (h2 : l2 < m) (h : d1 * m + l1 = d2 * m + l2) :
    d1 = d2 ∧ l1 = l2 := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h1
  have e1 : l1 = l2 := by
    have := congrArg (· % m) h
    rwa [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2] at this
  subst e1
  exact ⟨Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h), rfl⟩

theorem injective (m : ℕ) : Function.Injective (sortKey (m := m)) := by
  rintro ⟨⟨a, l⟩, hz⟩ ⟨⟨a', l'⟩, hw⟩ h
  have hz' : (l : ℕ) < a := hz
  have hw' : (l' : ℕ) < a' := hw
  obtain ⟨e1, e2⟩ : (a : ℕ) - l = (a' : ℕ) - l' ∧ (l : ℕ) = l' := eq_natCast l.2 l'.2 h
  show (⟨(a, l), hz⟩ : {z : Fin m × Fin m // z.2 < z.1}) = ⟨(a', l'), hw⟩
  have ea : a = a' := Fin.ext (by omega)
  have el : l = l' := Fin.ext e2
  subst ea el
  rfl

def Projection.mkOfCoords {m : ℕ} (a l : Fin m) (h : l < a) : Projection m := ⟨(a, l), h⟩

instance instLinearOrderPr (m : ℕ) : LinearOrder (Projection m) := LinearOrder.lift' sortKey (injective m)

instance instFintypeProjection (m : ℕ) : Fintype (Projection m) :=
  inferInstanceAs (Fintype {z : Fin m × Fin m // z.2 < z.1})

noncomputable def newtonPolygon (m : ℕ) : ℕ := Fintype.card (Projection m)

noncomputable def enumeration (m : ℕ) : Fin (newtonPolygon m) ≃o Projection m := Fintype.orderIsoFinOfCardEq (Projection m) rfl

theorem entry_of_lt {m : ℕ} {z w : Projection m} (h : (z.1.1 : ℕ) - z.1.2 < (w.1.1 : ℕ) - w.1.2) :
    (enumeration m).symm z < (enumeration m).symm w := by
  rw [OrderIso.lt_iff_lt]
  exact lt h

section
variable {m : ℕ} {R : Type u} [CommRing R]

theorem blockTriangular_map {S : Type u} [CommRing S] (f : R → S) (f0 : f 0 = 0) (f1 : f 1 = 1)
    {M : Matrix (Fin m) (Fin m) R} (hM : IsUpperTriangular M) : IsUpperTriangular (M.map f) :=
  ⟨fun a => by rw [Matrix.map_apply, hM.1, f1], fun a l h => by rw [Matrix.map_apply, hM.2 a l h, f0]⟩

theorem apply_one : IsUpperTriangular (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨fun a => Matrix.one_apply_eq a, fun _ _ h => Matrix.one_apply_ne (ne_of_lt h)⟩

theorem blockTriangular_mul {A B : Matrix (Fin m) (Fin m) R} (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) : IsUpperTriangular (A * B) := by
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

theorem mul_entry {A B : Matrix (Fin m) (Fin m) R} (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) {a l : Fin m}
    (hla : l < a) (h0 : ∀ k, l < k → k < a → A a k = 0) : (A * B) a l = A a l + B a l := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add l a (ne_of_lt hla)]
  · rw [hB.1, hA.1, mul_one, one_mul]
  · rintro k ⟨hkl, hka⟩
    rcases lt_or_gt_of_ne hkl with h | h
    · rw [hB.2 k l h, mul_zero]
    · rcases lt_or_gt_of_ne hka with h' | h'
      · rw [h0 k h h', zero_mul]
      · rw [hA.2 a k h', zero_mul]

theorem blockTriangular_inv {A : Matrix (Fin m) (Fin m) R} (hA : IsUpperTriangular A) : IsUpperTriangular A⁻¹ ∧ A * A⁻¹ = 1 := by
  have hlt : A.BlockTriangular OrderDual.toDual := fun i j h => hA.2 i j h
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A hlt]
    simp [hA.1]
  have hu : IsUnit A.det := hdet ▸ isUnit_one
  have hmul := Matrix.mul_nonsing_inv A hu
  let _ := Matrix.invertibleOfIsUnitDet A hu
  have hN : A⁻¹.BlockTriangular OrderDual.toDual := Matrix.blockTriangular_inv_of_blockTriangular hlt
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

noncomputable def fullSupport : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (newtonPolygon m)) κ) := fun a l =>
  if h : l < a then X ((enumeration m).symm (Projection.mkOfCoords a l h)) else if a = l then 1 else 0

noncomputable def fullGenerator : Fin (newtonPolygon m) → MvPolynomial (Fin m × Fin m) κ := fun i => X ((enumeration m) i).1

variable {κ m}

noncomputable def coords {R : Type u} (M : Matrix (Fin m) (Fin m) R) : Fin (newtonPolygon m) → R :=
  fun i => M ((enumeration m) i).1.1 ((enumeration m) i).1.2

theorem substitutionMatrix_of_lt {a l : Fin m} (h : l < a) : fullSupport κ m a l = X ((enumeration m).symm (Projection.mkOfCoords a l h)) := dif_pos h

theorem substitutionMatrix_diag (a : Fin m) : fullSupport κ m a a = 1 := by
  unfold fullSupport; rw [dif_neg (lt_irrefl a), if_pos rfl]

theorem substitutionMatrix_of_gt {a l : Fin m} (h : a < l) : fullSupport κ m a l = 0 := by
  unfold fullSupport; rw [dif_neg (not_lt.mpr h.le), if_neg (ne_of_lt h)]

theorem substitutionMatrix_entry (i : Fin (newtonPolygon m)) : fullSupport κ m ((enumeration m) i).1.1 ((enumeration m) i).1.2 = X i := by
  rw [substitutionMatrix_of_lt ((enumeration m) i).2]
  have e : Projection.mkOfCoords ((enumeration m) i).1.1 ((enumeration m) i).1.2 ((enumeration m) i).2 = (enumeration m) i := rfl
  rw [e, OrderIso.symm_apply_apply]

theorem blockTriangular_substitutionMatrix : IsUpperTriangular (fullSupport κ m) := ⟨substitutionMatrix_diag, fun _ _ h => substitutionMatrix_of_gt h⟩

variable {R : Type u} [CommRing R] [Algebra κ R]

theorem blockTriangular_substitutionMatrix_reindex (x : Fin (newtonPolygon m) → R) : IsUpperTriangular ((fullSupport κ m).map (aeval x)) :=
  blockTriangular_map _ (map_zero _) (map_one _) blockTriangular_substitutionMatrix

theorem map_coord {M : Matrix (Fin m) (Fin m) R} (hM : IsUpperTriangular M) :
    (fullSupport κ m).map (aeval (coords M)) = M := by
  ext a l
  rw [Matrix.map_apply]
  rcases lt_trichotomy l a with h | h | h
  · rw [substitutionMatrix_of_lt h, aeval_X]; unfold coords; rw [OrderIso.apply_symm_apply]; rfl
  · subst h; rw [substitutionMatrix_diag, map_one, hM.1]
  · rw [substitutionMatrix_of_gt h, map_zero, hM.2 a l h]

theorem coord_map (x : Fin (newtonPolygon m) → R) : coords ((fullSupport κ m).map (aeval x)) = x :=
  funext fun i => by unfold coords; rw [Matrix.map_apply, substitutionMatrix_entry, aeval_X]

theorem mul_apply (x : Fin (newtonPolygon m) → R) {B : Matrix (Fin m) (Fin m) R} (hB : IsUpperTriangular B) (j : Fin (newtonPolygon m))
    (h0 : ∀ j' < j, x j' = 0) : coords ((fullSupport κ m).map (aeval x) * B) j = x j + coords B j := by
  unfold coords
  rw [mul_entry (blockTriangular_substitutionMatrix_reindex x) hB ((enumeration m) j).2]
  · rw [Matrix.map_apply, substitutionMatrix_entry, aeval_X]
  · intro k hlk hka
    rw [Matrix.map_apply, substitutionMatrix_of_lt hka, aeval_X]
    apply h0
    have h1 := Fin.lt_def.mp hlk
    have h2 := Fin.lt_def.mp hka
    have : (enumeration m).symm (Projection.mkOfCoords ((enumeration m) j).1.1 k hka) < (enumeration m).symm ((enumeration m) j) :=
      entry_of_lt (show (((enumeration m) j).1.1 : ℕ) - (k : ℕ) < (((enumeration m) j).1.1 : ℕ) - (((enumeration m) j).1.2 : ℕ) by omega)
    rwa [OrderIso.symm_apply_apply] at this

end

section
variable (κ : Type u) [Field κ] (m : ℕ)

noncomputable def fullTower : Tower κ m (newtonPolygon m) where
  S := fullSupport κ m
  ξ := fullGenerator κ m
  ut := blockTriangular_substitutionMatrix
  zero := by
    have e : (0 : Fin (newtonPolygon m) → κ) = coords (1 : Matrix (Fin m) (Fin m) κ) := funext fun i => by
      unfold coords; rw [Matrix.one_apply_ne (ne_of_gt ((enumeration m) i).2)]; rfl
    rw [e]; exact map_coord apply_one
  retr i := by
    unfold fullGenerator entry; rw [aeval_X]; exact substitutionMatrix_entry i
  mul R _ _ x x' := by
    refine ⟨coords ((fullSupport κ m).map (aeval x) * (fullSupport κ m).map (aeval x')),
      (map_coord (blockTriangular_mul (blockTriangular_substitutionMatrix_reindex x) (blockTriangular_substitutionMatrix_reindex x'))).symm, fun i hi => ⟨fun l hl => ?_, ?_⟩⟩
    · rw [mul_apply x (blockTriangular_substitutionMatrix_reindex x') l (fun j' hj' => (hi j' (hj'.trans hl)).1), coord_map,
        (hi l hl).1, (hi l hl).2, add_zero]
    · rw [mul_apply x (blockTriangular_substitutionMatrix_reindex x') i (fun j' hj' => (hi j' hj').1), coord_map]
  inv R _ _ x := by
    obtain ⟨hN, hmul⟩ := blockTriangular_inv (blockTriangular_substitutionMatrix_reindex (κ := κ) x)
    refine ⟨coords ((fullSupport κ m).map (aeval x))⁻¹, by rw [map_coord hN]; exact hmul,
      fun i hi l hl => ?_⟩
    have := mul_apply (κ := κ) x hN l (fun j' hj' => hi j' (hj'.trans hl))
    rw [hmul, hi l hl, zero_add] at this
    rw [← this]; unfold coords; exact Matrix.one_apply_ne (ne_of_gt ((enumeration m) l).2)

theorem image_eq (R : Type u) [CommRing R] [Algebra κ R] :
    (fullTower κ m).image R = {g | IsUpperTriangular g} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩; exact blockTriangular_substitutionMatrix_reindex x
  · intro hg; exact ⟨coords g, map_coord hg⟩

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.SubstitutionMatrix
