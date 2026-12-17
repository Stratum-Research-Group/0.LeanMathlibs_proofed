import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.Multiplicity
section

open scoped Classical

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix (A : Finset ℕ) (f : A → (ℕ → ℚ)) : Matrix A A ℚ := fun i j => f j i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix_mulVec (A : Finset ℕ) (f : A → (ℕ → ℚ)) (x : A → ℚ) (i : A) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).mulVec x i = (∑ j, x j • f j) i := by
  simp only [Matrix.mulVec, dotProduct, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.det_columnMatrix_ne_zero_of_linearIndependent {A : Finset ℕ} {f : A → (ℕ → ℚ)} (hli : LinearIndependent ℚ f)
    (hs : ∀ j, ∀ k ∉ A, f j k = 0) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨x, hx, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hx
  have hsum : ∑ j, x j • f j = 0 := by
    funext k
    by_cases hk : k ∈ A
    · have := congrFun hmul ⟨k, hk⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix_mulVec] at this
      simpa using this
    · simp [Finset.sum_apply, hs _ k hk]
  funext j
  exact Fintype.linearIndependent_iff.mp hli x hsum j

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearIndependent_of_det_columnMatrix_ne_zero {A : Finset ℕ} {f : A → (ℕ → ℚ)} (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).det ≠ 0) :
    LinearIndependent ℚ f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).mulVec x = 0 := by
    funext i
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix_mulVec, hx]
    rfl
  exact fun j => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd this) j

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearIndependent_image_iff {A : Finset ℕ} {f : A → (ℕ → ℚ)} (hinj : Function.Injective f) :
    LinearIndependent ℚ (fun r : (Finset.univ.image f : Finset (ℕ → ℚ)) => (r : ℕ → ℚ)) ↔
      LinearIndependent ℚ f := by
  classical
  let e : A ≃ (Finset.univ.image f : Finset (ℕ → ℚ)) :=
    Equiv.ofBijective (fun j => ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨r, hr⟩ => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨j, rfl⟩⟩
  rw [← linearIndependent_equiv e]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_injective_enumeration {A : Finset ℕ} {R : Finset (ℕ → ℚ)} (h : R.card = A.card) :
    ∃ f : A → (ℕ → ℚ), Function.Injective f ∧ Finset.univ.image f = R := by
  classical
  have hc : Fintype.card A = Fintype.card R := by simp [h]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun j => (e j : ℕ → ℚ), fun a b hab => e.injective (Subtype.ext hab), ?_⟩
  ext r
  constructor
  · intro hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact (e j).2
  · intro hr
    exact Finset.mem_image.mpr ⟨e.symm ⟨r, hr⟩, Finset.mem_univ _, by simp⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity (A : Finset ℕ) (R : Finset (ℕ → ℚ)) : ℚ :=
  if h : Fintype.card A = Fintype.card R then
    |(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A (fun j => ((Fintype.equivOfCardEq h j : R) : ℕ → ℚ))).det| else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity_eq_abs_det {A : Finset ℕ} {f : A → (ℕ → ℚ)} (hinj : Function.Injective f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity A (Finset.univ.image f) = |(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).det| := by
  classical
  have hc : Fintype.card A = Fintype.card (Finset.univ.image f : Finset (ℕ → ℚ)) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_coe]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity
  rw [dif_pos hc]
  set e0 := Fintype.equivOfCardEq hc
  let e : A ≃ (Finset.univ.image f : Finset (ℕ → ℚ)) :=
    Equiv.ofBijective (fun j => ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨r, hr⟩ => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨j, rfl⟩⟩
  have hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A (fun j => ((e0 j : _) : ℕ → ℚ)) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).submatrix id (e0.trans e.symm) := by
    ext i j
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix, Matrix.submatrix_apply, id, Equiv.trans_apply]
    have : f (e.symm (e0 j)) = ((e0 j : _) : ℕ → ℚ) := by
      have := congrArg Subtype.val (e.apply_symm_apply (e0 j))
      exact this
    rw [this]
  rw [hm, Matrix.det_permute', abs_mul]
  generalize Equiv.Perm.sign (e0.trans e.symm) = u
  rcases Int.units_eq_one_or u with h | h <;> subst h <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.det_columnMatrix_update_sum {A : Finset ℕ} (f : A → (ℕ → ℚ)) (j0 : A) (x : A → ℚ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A (Function.update f j0 (∑ j, x j • f j))).det = x j0 * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).det := by
  classical
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A (Function.update f j0 (∑ j, x j • f j)) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).updateCol j0 (fun k => ∑ i, x i • (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f) k i) := by
    ext i j
    by_cases hj : j = j0
    · subst hj
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix, Finset.sum_apply]
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix, Function.update_of_ne hj, Matrix.updateCol_ne hj]
  rw [this, Matrix.det_updateCol_sum, smul_eq_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_linearForm_with_values {A : Finset ℕ} {f : A → (ℕ → ℚ)} (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).det ≠ 0) (y : A → ℚ) :
    ∃ m : ℕ → ℚ, ∀ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A m (f j) = y j := by
  classical
  set M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hd
  let x : A → ℚ := Matrix.vecMul y M⁻¹
  have hx : Matrix.vecMul x M = y := by
    simp only [x, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  refine ⟨fun k => if h : k ∈ A then x ⟨k, h⟩ else 0, fun j => ?_⟩
  rw [← hx]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
  rw [← Finset.sum_coe_sort A]
  simp only [Matrix.vecMul, dotProduct, M, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix]
  exact Finset.sum_congr rfl (fun i _ => by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_int_pow_mul_det_columnMatrix {A : Finset ℕ} {f : A → (ℕ → ℚ)} {D : ℕ}
    (h : ∀ j k, ∃ z : ℤ, (D : ℚ) * f j k = z) :
    ∃ z : ℤ, (D : ℚ) ^ A.card * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f).det = z := by
  classical
  choose z hz using h
  let N : Matrix A A ℤ := fun i j => z j i
  have hN : (D : ℚ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix A f = (Int.castRingHom ℚ).mapMatrix N := by
    ext i j
    show (D : ℚ) * f j i = ((z j i : ℤ) : ℚ)
    exact hz j i
  refine ⟨N.det, ?_⟩
  rw [← Fintype.card_coe A, ← Matrix.det_smul, hN, ← RingHom.map_det]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.Multiplicity
