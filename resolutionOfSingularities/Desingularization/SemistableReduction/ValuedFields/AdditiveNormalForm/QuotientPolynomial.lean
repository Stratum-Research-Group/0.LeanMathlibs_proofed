import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.QuotientPoint
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {n : ℕ} (T : Tower κ m (1 + n)) {r e' : ℕ} (T₁ : Tower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.image R ↔ g ∈ T.image R ∧ aeval (entry g) (T.ξ (initialBasisVector n)) = 0)
  (e : Fin r → Polynomial κ)

theorem point_map {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (v : Fin (r + 1) → B) (w : Fin e' → B) :
    (quotientPoint T T₁ e v w).map φ = quotientPoint T T₁ e (fun i => φ (v i)) (fun j => φ (w j)) := by
  have hf : (fun i => φ (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w i)) =
      Fin.append (fun l => φ (v l.succ) + Polynomial.aeval (φ (v 0)) (e l)) (fun j => φ (w j)) := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, map_add, Polynomial.aeval_algHom_apply]
    · rw [Fin.append_right, Fin.append_right]
  simp only [quotientPoint, Matrix.map_mul, sigma_map, map_aeval_map]
  rw [hf]

noncomputable def quotientModule : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ((r + 1) + e')) κ) :=
  quotientPoint T T₁ e (fun i => X (Fin.castAdd e' i)) (fun j => X (Fin.natAdd (r + 1) j))

theorem quotientPolynomial_map {R : Type u} [CommRing R] [Algebra κ R] (x : Fin ((r + 1) + e') → R) :
    (quotientModule T T₁ e).map (aeval x) = quotientPoint T T₁ e (fun i => x (Fin.castAdd e' i)) (fun j => x (Fin.natAdd (r + 1) j)) := by
  rw [quotientModule, point_map]
  simp only [aeval_X]

noncomputable def quotientGenerator : Fin ((r + 1) + e') → MvPolynomial (Fin m × Fin m) κ :=
  Fin.append (quotientSubspace T T₁ e) (quotientComplement T T₁)

include hsub in
theorem coord_quotientPolynomial {R : Type u} [CommRing R] [Algebra κ R] (x : Fin ((r + 1) + e') → R) (i : Fin ((r + 1) + e')) :
    aeval (entry ((quotientModule T T₁ e).map (aeval x))) (quotientGenerator T T₁ e i) = x i := by
  rw [quotientPolynomial_map]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [quotientGenerator, Fin.append_left]; exact (point_coord T T₁ hsub e _ _).1 i
  · rw [quotientGenerator, Fin.append_right]; exact (point_coord T T₁ hsub e _ _).2 j

end


section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {n : ℕ} (T : Tower κ m (1 + n)) {r e' : ℕ} (T₁ : Tower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.image R ↔ g ∈ T.image R ∧ aeval (entry g) (T.ξ (initialBasisVector n)) = 0)
  (e : Fin r → Polynomial κ) (he0 : ∀ l, (e l).coeff 0 = 0)
  (hV : ∀ l, T.IsCharacteristic (quotientSubspace T T₁ e l))

include hsub he0 hV in
theorem exists_term_zero : ∃ T₀ : Tower κ m ((r + 1) + e'), T₀.ξ = quotientGenerator T T₁ e ∧
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T₀.image R = T.image R := by
  have hQ : (quotientModule T T₁ e).map (aeval X) = quotientModule T T₁ e := by
    ext a b; simp only [Matrix.map_apply, aeval_X_left_apply]
  have hz : Fin.append (fun l => (0 : Fin (r + 1) → κ) l.succ + Polynomial.aeval ((0 : Fin (r + 1) → κ) 0) (e l))
      (0 : Fin e' → κ) = 0 := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Pi.zero_apply, Pi.zero_apply, eval_zero (R := κ) e l he0, add_zero]; rfl
    · rw [Fin.append_right]; rfl
  have hW : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) j,
      aeval (entry g) (quotientGenerator T T₁ e (Fin.natAdd (r + 1) j)) = aeval (entry (splittingMap T g)) (T₁.ξ (Fin.natAdd r j)) := by
    intro R _ _ g j; rw [quotientGenerator, Fin.append_right, eval_W_pow_card]
  have hVl : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) i,
      aeval (entry g) (quotientGenerator T T₁ e (Fin.castAdd e' i)) = aeval (entry g) (quotientSubspace T T₁ e i) := by
    intro R _ _ g i; rw [quotientGenerator, Fin.append_left]
  have hpre : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.image R, ∀ g' ∈ T.image R,
      ∀ i : Fin ((r + 1) + e'),
      (∀ l, l < i → aeval (entry g) (quotientGenerator T T₁ e l) = 0 ∧ aeval (entry g') (quotientGenerator T T₁ e l) = 0) →
      (∀ l, l < i → aeval (entry (g * g')) (quotientGenerator T T₁ e l) = 0) ∧
        aeval (entry (g * g')) (quotientGenerator T T₁ e i) = aeval (entry g) (quotientGenerator T T₁ e i) + aeval (entry g') (quotientGenerator T T₁ e i) := by
    intro R _ _ g hg g' hg' i hi
    induction i using Fin.addCases with
    | left i =>
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.addCases with
        | left l =>
          have h0 := hi (Fin.castAdd e' l) hl
          rw [hVl, hVl] at h0
          rw [hVl, hV l R g hg g' hg', h0.1, h0.2, add_zero]
        | right j =>
          exfalso
          have := Fin.lt_def.mp hl
          simp at this
          omega
      · rw [hVl, hVl, hVl]; exact hV i R g hg g' hg'
    | right j =>
      have hV0 : ∀ i', aeval (entry g) (quotientSubspace T T₁ e i') = 0 ∧ aeval (entry g') (quotientSubspace T T₁ e i') = 0 := by
        intro i'
        have h0 := hi (Fin.castAdd e' i') (by rw [Fin.lt_def]; simp; omega)
        rw [hVl, hVl] at h0; exact h0
      have hW0 : ∀ j', j' < j → aeval (entry g) (quotientGenerator T T₁ e (Fin.natAdd (r + 1) j')) = 0 ∧
          aeval (entry g') (quotientGenerator T T₁ e (Fin.natAdd (r + 1) j')) = 0 := fun j' hj' =>
        hi _ (by rw [Fin.lt_def] at hj' ⊢; simp; omega)
      have hx : aeval (entry g) (T.ξ (initialBasisVector n)) = 0 := by
        have := (hV0 0).1; simpa [quotientSubspace] using this
      have hx' : aeval (entry g') (T.ξ (initialBasisVector n)) = 0 := by
        have := (hV0 0).2; simpa [quotientSubspace] using this
      have hxx : aeval (entry (g * g')) (T.ξ (initialBasisVector n)) = 0 := by
        rw [firstCoord_add T hg hg', hx, hx', add_zero]
      have hg1 := firstGenerator_of_firstCoord_eq_zero T hx
      have hg1' := firstGenerator_of_firstCoord_eq_zero T hx'
      have hgg1 := firstGenerator_of_firstCoord_eq_zero T hxx
      have m1 : g ∈ T₁.image R := (hsub R g).2 ⟨hg, hx⟩
      have m1' : g' ∈ T₁.image R := (hsub R g').2 ⟨hg', hx'⟩
      have hY : ∀ (h : Matrix (Fin m) (Fin m) R), aeval (entry h) (T.ξ (initialBasisVector n)) = 0 →
          (∀ i', aeval (entry h) (quotientSubspace T T₁ e i') = 0) → ∀ l, aeval (entry h) (T₁.ξ (Fin.castAdd e' l)) = 0 := by
        intro h h0 hv l
        have := hv l.succ
        simp only [quotientSubspace, Fin.cons_succ] at this
        rw [eval_Y_pow_card, eval_Y_pow, firstGenerator_of_firstCoord_eq_zero T h0, h0, eval_zero e l he0, sub_zero] at this
        exact this
      have key := mul_coord T₁ m1 m1' (Fin.natAdd r j) (by
        intro l hl
        induction l using Fin.addCases with
        | left l => exact ⟨hY g hx (fun i' => (hV0 i').1) l, hY g' hx' (fun i' => (hV0 i').2) l⟩
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          have := hW0 j' hj'
          rw [hW, hW, hg1, hg1'] at this
          exact this)
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.addCases with
        | left l =>
          rw [hVl, hV l R g hg g' hg', (hV0 l).1, (hV0 l).2, add_zero]
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          rw [hW, hgg1]
          exact key.1 _ (by rw [Fin.lt_def] at hj' ⊢; simpa using hj')
      · rw [hW, hW, hW, hgg1, hg1, hg1']
        exact key.2
  obtain ⟨T₀, -, hξ, hIm⟩ := mk_spec (quotientModule T T₁ e) (quotientGenerator T T₁ e) (fun R _ _ => T.image R)
    (by rw [quotientModule, quotientPoint]; exact isUpperTriangular_mul (of_mem T (sigma_mem T _)) (isUpperTriangular_map _ T₁.ut))
    (by
      rw [quotientPolynomial_map]
      show quotientPoint T T₁ e (0 : Fin (r + 1) → κ) (0 : Fin e' → κ) = 1
      rw [quotientPoint, hz, set_zero T₁ κ, Pi.zero_apply, sigma_zero, one_mul])
    (fun i => by rw [← hQ, coord_quotientPolynomial T T₁ hsub e])
    (fun R _ _ x => by rw [quotientPolynomial_map]; exact point_mem T T₁ hsub e _ _)
    (fun R _ _ g hg => by
      rw [quotientPolynomial_map]
      simp only [hVl, hW]
      conv_lhs => rw [eq_point T T₁ hsub e hg]
      simp only [eval_W_pow_card])
    (fun R _ _ g hg g' hg' => mul_mem T hg hg')
    (fun R _ _ g hg => by
      obtain ⟨h, hh, hgh, -⟩ := inv_mem T hg
      exact ⟨h, hh, hgh⟩)
    hpre
  exact ⟨T₀, hξ, hIm⟩

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting
