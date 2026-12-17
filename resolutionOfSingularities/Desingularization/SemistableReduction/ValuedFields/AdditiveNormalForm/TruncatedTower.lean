import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.SubstitutionMatrix
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.SubstitutionMatrix

section
variable {κ : Type u} [Field κ] {m n : ℕ} (T : Tower κ m n) {R : Type u} [CommRing R] [Algebra κ R]

theorem leftInverse (x : Fin n → R) (i : Fin n) : aeval (entry (T.S.map (aeval x))) (T.ξ i) = x i := by
  have e : entry (T.S.map (aeval x)) = fun z => aeval x (entry T.S z) := rfl
  rw [e, ← comp_aeval_apply, T.retr, aeval_X]

theorem map_injective {x x' : Fin n → R} (h : T.S.map (aeval x) = T.S.map (aeval x')) : x = x' :=
  funext fun i => by rw [← leftInverse T x i, ← leftInverse T x' i, h]

theorem map_zero : T.S.map (aeval (0 : Fin n → R)) = 1 := by
  ext a l
  rw [Matrix.map_apply]
  have h := congrFun (congrFun T.zero a) l
  rw [Matrix.map_apply] at h
  have e : aeval (0 : Fin n → R) (T.S a l) = Algebra.ofId κ R (aeval (0 : Fin n → κ) (T.S a l)) := by
    have h0 : (fun i => Algebra.ofId κ R ((0 : Fin n → κ) i)) = (0 : Fin n → R) := by
      funext i; simp
    rw [comp_aeval_apply, h0]
  rw [e, h]
  by_cases hal : a = l
  · subst hal; simp
  · simp [Matrix.one_apply_ne hal]

end

section
variable {κ : Type u} [Field κ] {m r e : ℕ} (T : Tower κ m (r + e))

def extendByZero {R : Type u} [Zero R] (x : Fin e → R) : Fin (r + e) → R := Fin.append (fun _ : Fin r => 0) x

theorem extendByZero_lt {R : Type u} [Zero R] (x : Fin e → R) (l : Fin (r + e)) (h : (l : ℕ) < r) :
    extendByZero (r := r) x l = 0 := by
  have : l = Fin.castAdd e ⟨l, h⟩ := Fin.ext rfl
  rw [this, extendByZero, Fin.append_left]

theorem extendByZero_natCast {R : Type u} [Zero R] (x : Fin e → R) (j : Fin e) :
    extendByZero (r := r) x (Fin.natAdd r j) = x j := by
  rw [extendByZero, Fin.append_right]

theorem extendByZero_zero {R : Type u} [Zero R] : extendByZero (r := r) (0 : Fin e → R) = 0 := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [extendByZero, Fin.append_left]; rfl
  · rw [extendByZero_natCast]; rfl

theorem extendByZero_apply_of_lt {R : Type u} [Zero R] (x : Fin e → R) (j : Fin e) (h : ∀ l < j, x l = 0) :
    ∀ l < Fin.natAdd r j, extendByZero (r := r) x l = 0 := by
  intro l hl
  by_cases hr : (l : ℕ) < r
  · exact extendByZero_lt x l hr
  · have hl' := Fin.lt_def.mp hl
    simp only [Fin.val_natAdd] at hl'
    have hle : (l : ℕ) - r < e := by have := l.2; omega
    have e1 : l = Fin.natAdd r ⟨(l : ℕ) - r, hle⟩ := Fin.ext (by simp; omega)
    rw [e1, extendByZero_natCast]
    exact h _ (Fin.lt_def.mpr (by simp; omega))

theorem eq_extendByZero {R : Type u} [Zero R] (x : Fin (r + e) → R) (h : ∀ l : Fin (r + e), (l : ℕ) < r → x l = 0) :
    x = extendByZero (fun j => x (Fin.natAdd r j)) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [extendByZero, Fin.append_left]; exact h _ l.2
  · rw [extendByZero_natCast]

noncomputable def towerVariable : Fin (r + e) → MvPolynomial (Fin e) κ := extendByZero X

theorem map_X {R : Type u} [CommRing R] [Algebra κ R] (x : Fin e → R) :
    (T.S.map (aeval (towerVariable (κ := κ) (r := r)))).map (aeval x) = T.S.map (aeval (extendByZero x)) := by
  ext a l
  simp only [Matrix.map_apply]
  have h : (fun i => aeval x (towerVariable (κ := κ) (r := r) i)) = extendByZero x := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · rw [towerVariable, extendByZero, extendByZero, Fin.append_left, Fin.append_left, _root_.map_zero]
    · rw [towerVariable, extendByZero_natCast, extendByZero_natCast, aeval_X]
  rw [comp_aeval_apply, h]

end

section
variable {κ : Type u} [Field κ] {m r e : ℕ} (T : Tower κ m (r + e))

theorem le_of_mem {R : Type u} [CommRing R] [Algebra κ R] (Q : Fin (r + e) → Prop) (x3 : Fin (r + e) → R)
    (hQ : ∀ l : Fin (r + e), (l : ℕ) < r → Q l)
    (h0 : (∀ i, Q i) → T.S.map (aeval x3) = 1)
    (hfil : ∀ i : Fin (r + e), (∀ l, l < i → Q l) → ∀ l, l < i → x3 l = 0) :
    ∀ l : Fin (r + e), (l : ℕ) < r → x3 l = 0 := by
  intro l hl
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    have h1 := h0 (fun i => hQ i i.2)
    rw [← map_zero T] at h1
    rw [map_injective T h1]; rfl
  · refine hfil (Fin.natAdd r ⟨0, he⟩) (fun l' hl' => hQ l' ?_) l (Fin.lt_def.mpr (by simp; omega))
    have := Fin.lt_def.mp hl'
    simp at this; omega

noncomputable def truncatedTower : Tower κ m e where
  S := T.S.map (aeval (towerVariable (κ := κ) (r := r)))
  ξ j := T.ξ (Fin.natAdd r j)
  ut := blockTriangular_map _ (_root_.map_zero _) (map_one _) T.ut
  zero := by rw [map_X, extendByZero_zero]; exact T.zero
  retr j := by rw [leftInverse T towerVariable (Fin.natAdd r j), towerVariable, extendByZero_natCast]
  mul R _ _ x x' := by
    obtain ⟨x3, hx3, hfil⟩ := T.mul R (extendByZero x) (extendByZero x')
    have hlow : ∀ l : Fin (r + e), (l : ℕ) < r → x3 l = 0 := by
      refine le_of_mem T (fun l => extendByZero x l = 0 ∧ extendByZero x' l = 0) x3
        (fun l hl => ⟨extendByZero_lt x l hl, extendByZero_lt x' l hl⟩) (fun h => ?_) (fun i hi => (hfil i hi).1)
      have e1 : extendByZero (r := r) x = 0 := funext fun i => (h i).1
      have e2 : extendByZero (r := r) x' = 0 := funext fun i => (h i).2
      rw [← hx3, e1, e2, map_zero, one_mul]
    have hx3e := eq_extendByZero x3 hlow
    have hfil' : ∀ j : Fin e, (∀ l, l < j → x l = 0 ∧ x' l = 0) →
        (∀ l, l < Fin.natAdd r j → x3 l = 0) ∧ x3 (Fin.natAdd r j) = extendByZero x (Fin.natAdd r j) + extendByZero x' (Fin.natAdd r j) :=
      fun j hj => hfil _ (fun l' hl' => ⟨extendByZero_apply_of_lt x j (fun l hl => (hj l hl).1) l' hl',
        extendByZero_apply_of_lt x' j (fun l hl => (hj l hl).2) l' hl'⟩)
    refine ⟨fun j => x3 (Fin.natAdd r j), ?_, fun j hj => ⟨fun l hl => ?_, ?_⟩⟩
    · rw [map_X, map_X, map_X, hx3, ← hx3e]
    · exact (hfil' j hj).1 _ (Fin.lt_def.mpr (by simp [Fin.lt_def.mp hl]))
    · simp only
      rw [(hfil' j hj).2, extendByZero_natCast, extendByZero_natCast]
  inv R _ _ x := by
    obtain ⟨x3, hx3, hfil⟩ := T.inv R (extendByZero x)
    have hlow : ∀ l : Fin (r + e), (l : ℕ) < r → x3 l = 0 := by
      refine le_of_mem T (fun l => extendByZero x l = 0) x3 (fun l hl => extendByZero_lt x l hl) (fun h => ?_) hfil
      have e1 : extendByZero (r := r) x = 0 := funext fun i => h i
      rw [e1, map_zero, one_mul] at hx3
      exact hx3
    have hx3e := eq_extendByZero x3 hlow
    refine ⟨fun j => x3 (Fin.natAdd r j), ?_, fun j hj l hl => ?_⟩
    · rw [map_X, map_X, ← hx3e]; exact hx3
    · exact hfil _ (extendByZero_apply_of_lt x j hj) _ (Fin.lt_def.mpr (by simp [Fin.lt_def.mp hl]))

theorem image_truncation_eq (R : Type u) [CommRing R] [Algebra κ R] :
    (truncatedTower T).image R = {g ∈ T.image R | ∀ l, aeval (entry g) (T.ξ (Fin.castAdd e l)) = 0} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    have hS : (truncatedTower T).S.map (aeval x) = T.S.map (aeval (extendByZero x)) := map_X T x
    refine ⟨⟨extendByZero x, hS.symm⟩, fun l => ?_⟩
    beta_reduce
    rw [hS, leftInverse, extendByZero, Fin.append_left]
  · rintro ⟨⟨x, rfl⟩, hx⟩
    have hlow : ∀ l : Fin (r + e), (l : ℕ) < r → x l = 0 := fun l hl => by
      have := hx ⟨l, hl⟩
      beta_reduce at this
      rwa [leftInverse, show Fin.castAdd e ⟨(l : ℕ), hl⟩ = l from Fin.ext rfl] at this
    refine ⟨fun j => x (Fin.natAdd r j), ?_⟩
    have hS : (truncatedTower T).S.map (aeval (fun j => x (Fin.natAdd r j))) =
        T.S.map (aeval (extendByZero (fun j => x (Fin.natAdd r j)))) := map_X T _
    beta_reduce
    rw [hS, ← eq_extendByZero x hlow]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.SubstitutionMatrix
