import Mathlib
namespace Desingularization.FunctorialResolution.OrbitSeparation

open Matrix

noncomputable section

section

variable {D : Type*} [CommRing D] {m n ρ : ℕ}

def borderedColumn (V : Matrix (Fin m) (Fin n) D) (f : Fin ρ → Fin m) (g : Fin ρ → Fin n) (j : Fin n) : Fin n → D :=
  fun l => (if l = j then (V.submatrix f g).det else 0) -
    ∑ p, (adjugate (V.submatrix f g) *ᵥ fun q => V (f q) j) p * (if l = g p then 1 else 0)

lemma borderedColumn_map {D' : Type*} [CommRing D'] (σ : D →+* D') (V : Matrix (Fin m) (Fin n) D)
    (f : Fin ρ → Fin m) (g : Fin ρ → Fin n) (j l : Fin n) :
    borderedColumn (V.map σ) f g j l = σ (borderedColumn V f g j l) := by
  simp only [borderedColumn, map_sub, map_sum, map_mul, apply_ite σ, map_zero, map_one]
  have hsub : (V.map σ).submatrix f g = σ.mapMatrix (V.submatrix f g) := rfl
  rw [hsub, ← RingHom.map_det, ← RingHom.map_adjugate]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [RingHom.map_mulVec]
  rfl

lemma mulVec_borderedColumn (V : Matrix (Fin m) (Fin n) D) (f : Fin ρ → Fin m) (g : Fin ρ → Fin n) (j : Fin n)
    (i : Fin m) :
    (V *ᵥ borderedColumn V f g j) i = (V.submatrix f g).det * V i j -
      ∑ p, V i (g p) * (adjugate (V.submatrix f g) *ᵥ fun q => V (f q) j) p := by
  simp only [mulVec, dotProduct, borderedColumn, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring_nf

lemma eq_sum_borderedColumn (V : Matrix (Fin m) (Fin n) D) (f : Fin ρ → Fin m) (g : Fin ρ → Fin n)
    (hg : Function.Injective g) (hu : IsUnit (V.submatrix f g).det) (y : Fin n → D)
    (hy : ∀ q, (V *ᵥ y) (f q) = 0) :
    y = ∑ j : {j : Fin n // j ∉ Set.range g}, (y j * hu.unit⁻¹) • borderedColumn V f g j := by
  classical
  set A := V.submatrix f g with hAdef
  have hde : A.det * (hu.unit⁻¹ : Dˣ) = 1 := hu.mul_val_inv
  have hsplit : ∀ F : Fin n → D,
      ∑ l, F l = ∑ p, F (g p) + ∑ j : {j : Fin n // j ∉ Set.range g}, F j := by
    intro F
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Set.range g) F]
    congr 1
    symm
    convert Fintype.sum_equiv (Equiv.ofInjective g hg) (fun p => F (g p)) (fun x : Set.range g => F x)
      (fun p => rfl)
  set w : Fin ρ → D := fun q => ∑ j : {j : Fin n // j ∉ Set.range g}, V (f q) j * y j with hwdef
  have hw : w = -(A *ᵥ (y ∘ g)) := by
    funext q
    have h := hy q
    simp only [mulVec, dotProduct] at h
    rw [hsplit] at h
    simp only [Pi.neg_apply, mulVec, dotProduct, hAdef, Matrix.submatrix_apply, Function.comp_apply, w]
    linear_combination h
  have key : adjugate A *ᵥ w = -(A.det • (y ∘ g)) := by
    rw [hw, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  funext l
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, borderedColumn]
  by_cases hl : l ∈ Set.range g
  · obtain ⟨p0, rfl⟩ := hl
    have hne : ∀ j : {j : Fin n // j ∉ Set.range g}, g p0 ≠ j := fun j h => j.2 ⟨p0, h⟩
    simp only [hne, if_false, hg.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, zero_sub]
    have hk := congrFun key p0
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hk
    have : ∑ j : {j : Fin n // j ∉ Set.range g},
        y j * (hu.unit⁻¹ : Dˣ) * -(adjugate A *ᵥ fun q => V (f q) j) p0 =
        -((hu.unit⁻¹ : Dˣ) : D) * (adjugate A *ᵥ w) p0 := by
      simp only [mulVec, dotProduct, w, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hk]
    linear_combination (-(y (g p0))) * hde
  · have hne : ∀ p, l ≠ g p := fun p h => hl ⟨p, h.symm⟩
    simp only [hne, if_false, mul_zero, Finset.sum_const_zero, sub_zero, mul_ite]
    rw [Finset.sum_eq_single ⟨l, hl⟩]
    · simp only [if_true]
      linear_combination (-(y l)) * hde
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Subtype.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h

end

section

variable {R : Type*} [CommRing R] [IsDomain R] {m n ρ : ℕ}

lemma det_fromBlocks_single (A : Matrix (Fin ρ) (Fin ρ) R) (hA : A.det ≠ 0) (B : Matrix (Fin ρ) (Fin 1) R)
    (C : Matrix (Fin 1) (Fin ρ) R) (d : Matrix (Fin 1) (Fin 1) R) :
    (fromBlocks A B C d).det = A.det * d 0 0 - (C * adjugate A * B) 0 0 := by
  classical
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  apply hφ
  have hdet : (A.map φ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff φ hφ).mpr hA
  letI : Invertible (A.map φ) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hdet)
  have h1 : φ (fromBlocks A B C d).det = (fromBlocks (A.map φ) (B.map φ) (C.map φ) (d.map φ)).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.fromBlocks_map]
  rw [h1, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one, Matrix.invOf_eq_nonsing_inv, Matrix.inv_def,
    Ring.inverse_eq_inv']
  simp only [Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    map_sub, map_mul]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply φ A, ← RingHom.map_adjugate,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul]
  have : (A.map φ).det * (A.map φ).det⁻¹ = 1 := mul_inv_cancel₀ hdet
  simp only [Matrix.map_apply]
  linear_combination (-φ ((C * A.adjugate * B) 0 0)) * this

theorem exists_kernel_basis (V : Matrix (Fin m) (Fin n) R) :
    ∃ (δ : R) (dl : ℕ) (Kb : Matrix (Fin n) (Fin dl) R) (Lb : Matrix (Fin dl) (Fin n) R),
      δ ≠ 0 ∧ V * Kb = 0 ∧ Lb * Kb = δ • (1 : Matrix (Fin dl) (Fin dl) R) ∧
      ∀ (D : Type*) [CommRing D] (σ : R →+* D), IsUnit (σ δ) → ∀ y : Fin n → D,
        (V.map σ) *ᵥ y = 0 → y ∈ LinearMap.range (Kb.map σ).mulVecLin := by
  classical
  let Pm : ℕ → Prop := fun r =>
    ∃ (f : Fin r → Fin m) (g : Fin r → Fin n), (V.submatrix f g).det ≠ 0
  have hinj : ∀ {r : ℕ} (f : Fin r → Fin m) (g : Fin r → Fin n),
      (V.submatrix f g).det ≠ 0 → Function.Injective g := by
    intro r f g h a b hab
    by_contra hne
    exact h (Matrix.det_zero_of_column_eq hne (fun k => by simp [hab]))
  have hP0 : Pm 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩
  have hbound : ∀ r, Pm r → r ≤ n := by
    rintro r ⟨f, g, h⟩
    simpa using Fintype.card_le_of_injective g (hinj f g h)
  have hPr : Pm (Nat.findGreatest Pm n) := Nat.findGreatest_spec (Nat.zero_le n) hP0
  have hnot : ¬ Pm (Nat.findGreatest Pm n + 1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ h) h
  generalize Nat.findGreatest Pm n = r at hPr hnot
  obtain ⟨f, g, hA⟩ := hPr
  have hg : Function.Injective g := hinj f g hA
  set A := V.submatrix f g with hAdef
  have hvan : ∀ (i : Fin m) (j : Fin n),
      A.det * V i j - ∑ p, V i (g p) * (adjugate A *ᵥ fun q => V (f q) j) p = 0 := by
    intro i j
    have h4 := det_fromBlocks_single A hA (Matrix.of fun q (_ : Fin 1) => V (f q) j)
      (Matrix.of fun (_ : Fin 1) p => V i (g p)) (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => V i j)
    have hblk : fromBlocks A (Matrix.of fun q (_ : Fin 1) => V (f q) j)
        (Matrix.of fun (_ : Fin 1) p => V i (g p)) (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => V i j) =
        V.submatrix (Sum.elim f fun _ => i) (Sum.elim g fun _ => j) := by
      ext (a | a) (b | b) <;> rfl
    have hz : (fromBlocks A (Matrix.of fun q (_ : Fin 1) => V (f q) j)
        (Matrix.of fun (_ : Fin 1) p => V i (g p))
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => V i j)).det = 0 := by
      rw [hblk, ← Matrix.det_submatrix_equiv_self (finSumFinEquiv.symm : Fin (r + 1) ≃ Fin r ⊕ Fin 1),
        Matrix.submatrix_submatrix]
      by_contra hne
      exact hnot ⟨_, _, hne⟩
    rw [hz, Matrix.mul_assoc] at h4
    simp only [Matrix.of_apply, Matrix.mul_apply, mulVec, dotProduct] at h4 ⊢
    linear_combination -h4
  let e := (Fintype.equivFin {j : Fin n // j ∉ Set.range g}).symm
  refine ⟨A.det, Fintype.card {j : Fin n // j ∉ Set.range g},
    Matrix.of fun l k => borderedColumn V f g (e k) l,
    Matrix.of fun k l => if l = (e k : Fin n) then 1 else 0, hA, ?_, ?_, ?_⟩
  · ext i k
    have h2 := mulVec_borderedColumn V f g (e k) i
    simp only [mulVec, dotProduct] at h2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [h2]
    exact hvan i _
  · ext k k'
    have hne : ∀ p, (e k : Fin n) ≠ g p := fun p h => (e k).2 ⟨p, h.symm⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, borderedColumn,
      hne, if_false, mul_zero, Finset.sum_const_zero, sub_zero]
    by_cases hk : k = k'
    · subst hk
      simp [hAdef]
    · have hv : (e k : Fin n) ≠ e k' := fun h => hk (e.injective (Subtype.ext h))
      simp [hk, hv]
  · intro D _ σ hσ y hy
    have hu : IsUnit ((V.map σ).submatrix f g).det := by
      have hm : (V.map σ).submatrix f g = σ.mapMatrix A := rfl
      rw [hm, ← RingHom.map_det]
      exact hσ
    have hy' : ∀ q, ((V.map σ) *ᵥ y) (f q) = 0 := fun q => by rw [hy]; rfl
    have h3 := eq_sum_borderedColumn (V.map σ) f g hg hu y hy'
    rw [LinearMap.mem_range]
    refine ⟨fun k => y (e k) * (hu.unit⁻¹ : Dˣ), ?_⟩
    rw [Matrix.mulVecLin_apply]
    conv_rhs => rw [h3]
    funext l
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, borderedColumn_map]
    exact Fintype.sum_equiv e _ _ (fun k => by ring)

end

end

end Desingularization.FunctorialResolution.OrbitSeparation
