import Desingularization.SemistableReduction.AdditivePolynomials.GenericUnitriangularMatrix

open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.GenericUnitriangularMatrix

section
variable {κ : Type u} [Field κ] {m n : ℕ} (T : UnipotentTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]

theorem aeval_coordinates_entries_map_aeval (x : Fin n → R) (i : Fin n) : aeval (entries (T.S.map (aeval x))) (T.ξ i) = x i := by
  have e : entries (T.S.map (aeval x)) = fun z => aeval x (entries T.S z) := rfl
  rw [e, ← comp_aeval_apply, T.retr, aeval_X]

theorem matrix_map_aeval_injective {x x' : Fin n → R} (h : T.S.map (aeval x) = T.S.map (aeval x')) : x = x' :=
  funext fun i => by rw [← aeval_coordinates_entries_map_aeval T x i, ← aeval_coordinates_entries_map_aeval T x' i, h]

theorem matrix_map_aeval_zero : T.S.map (aeval (0 : Fin n → R)) = 1 := by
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
variable {κ : Type u} [Field κ] {m r e : ℕ} (T : UnipotentTower κ m (r + e))

def prependZeros {R : Type u} [Zero R] (x : Fin e → R) : Fin (r + e) → R := Fin.append (fun _ : Fin r => 0) x

theorem prependZeros_apply_of_lt {R : Type u} [Zero R] (x : Fin e → R) (l : Fin (r + e)) (h : (l : ℕ) < r) :
    prependZeros (r := r) x l = 0 := by
  have : l = Fin.castAdd e ⟨l, h⟩ := Fin.ext rfl
  rw [this, prependZeros, Fin.append_left]

theorem prependZeros_natAdd {R : Type u} [Zero R] (x : Fin e → R) (j : Fin e) :
    prependZeros (r := r) x (Fin.natAdd r j) = x j := by
  rw [prependZeros, Fin.append_right]

theorem prependZeros_zero {R : Type u} [Zero R] : prependZeros (r := r) (0 : Fin e → R) = 0 := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [prependZeros, Fin.append_left]; rfl
  · rw [prependZeros_natAdd]; rfl

theorem prependZeros_eq_zero_of_lt_natAdd {R : Type u} [Zero R] (x : Fin e → R) (j : Fin e) (h : ∀ l < j, x l = 0) :
    ∀ l < Fin.natAdd r j, prependZeros (r := r) x l = 0 := by
  intro l hl
  by_cases hr : (l : ℕ) < r
  · exact prependZeros_apply_of_lt x l hr
  · have hl' := Fin.lt_def.mp hl
    simp only [Fin.val_natAdd] at hl'
    have hle : (l : ℕ) - r < e := by have := l.2; omega
    have e1 : l = Fin.natAdd r ⟨(l : ℕ) - r, hle⟩ := Fin.ext (by simp; omega)
    rw [e1, prependZeros_natAdd]
    exact h _ (Fin.lt_def.mpr (by simp; omega))

theorem eq_prependZeros_of_eq_zero {R : Type u} [Zero R] (x : Fin (r + e) → R) (h : ∀ l : Fin (r + e), (l : ℕ) < r → x l = 0) :
    x = prependZeros (fun j => x (Fin.natAdd r j)) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [prependZeros, Fin.append_left]; exact h _ l.2
  · rw [prependZeros_natAdd]

noncomputable def prependZerosSubstitution : Fin (r + e) → MvPolynomial (Fin e) κ := prependZeros X

theorem map_aeval_prependZerosSubstitution {R : Type u} [CommRing R] [Algebra κ R] (x : Fin e → R) :
    (T.S.map (aeval (prependZerosSubstitution (κ := κ) (r := r)))).map (aeval x) = T.S.map (aeval (prependZeros x)) := by
  ext a l
  simp only [Matrix.map_apply]
  have h : (fun i => aeval x (prependZerosSubstitution (κ := κ) (r := r) i)) = prependZeros x := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · rw [prependZerosSubstitution, prependZeros, prependZeros, Fin.append_left, Fin.append_left, map_zero]
    · rw [prependZerosSubstitution, prependZeros_natAdd, prependZeros_natAdd, aeval_X]
  rw [comp_aeval_apply, h]

end

section
variable {κ : Type u} [Field κ] {m r e : ℕ} (T : UnipotentTower κ m (r + e))

theorem apply_eq_zero_of_lt_of_filtration {R : Type u} [CommRing R] [Algebra κ R] (Q : Fin (r + e) → Prop) (x3 : Fin (r + e) → R)
    (hQ : ∀ l : Fin (r + e), (l : ℕ) < r → Q l)
    (h0 : (∀ i, Q i) → T.S.map (aeval x3) = 1)
    (hfil : ∀ i : Fin (r + e), (∀ l, l < i → Q l) → ∀ l, l < i → x3 l = 0) :
    ∀ l : Fin (r + e), (l : ℕ) < r → x3 l = 0 := by
  intro l hl
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    have h1 := h0 (fun i => hQ i i.2)
    rw [← matrix_map_aeval_zero T] at h1
    rw [matrix_map_aeval_injective T h1]; rfl
  · refine hfil (Fin.natAdd r ⟨0, he⟩) (fun l' hl' => hQ l' ?_) l (Fin.lt_def.mpr (by simp; omega))
    have := Fin.lt_def.mp hl'
    simp at this; omega

noncomputable def vanishingPrefixSubtower : UnipotentTower κ m e where
  S := T.S.map (aeval (prependZerosSubstitution (κ := κ) (r := r)))
  ξ j := T.ξ (Fin.natAdd r j)
  ut := isUnitriangular_map _ (map_zero _) (map_one _) T.ut
  zero := by rw [map_aeval_prependZerosSubstitution, prependZeros_zero]; exact T.zero
  retr j := by rw [aeval_coordinates_entries_map_aeval T prependZerosSubstitution (Fin.natAdd r j), prependZerosSubstitution, prependZeros_natAdd]
  mul R _ _ x x' := by
    obtain ⟨x3, hx3, hfil⟩ := T.mul R (prependZeros x) (prependZeros x')
    have hlow : ∀ l : Fin (r + e), (l : ℕ) < r → x3 l = 0 := by
      refine apply_eq_zero_of_lt_of_filtration T (fun l => prependZeros x l = 0 ∧ prependZeros x' l = 0) x3
        (fun l hl => ⟨prependZeros_apply_of_lt x l hl, prependZeros_apply_of_lt x' l hl⟩) (fun h => ?_) (fun i hi => (hfil i hi).1)
      have e1 : prependZeros (r := r) x = 0 := funext fun i => (h i).1
      have e2 : prependZeros (r := r) x' = 0 := funext fun i => (h i).2
      rw [← hx3, e1, e2, matrix_map_aeval_zero, one_mul]
    have hx3e := eq_prependZeros_of_eq_zero x3 hlow
    have hfil' : ∀ j : Fin e, (∀ l, l < j → x l = 0 ∧ x' l = 0) →
        (∀ l, l < Fin.natAdd r j → x3 l = 0) ∧ x3 (Fin.natAdd r j) = prependZeros x (Fin.natAdd r j) + prependZeros x' (Fin.natAdd r j) :=
      fun j hj => hfil _ (fun l' hl' => ⟨prependZeros_eq_zero_of_lt_natAdd x j (fun l hl => (hj l hl).1) l' hl',
        prependZeros_eq_zero_of_lt_natAdd x' j (fun l hl => (hj l hl).2) l' hl'⟩)
    refine ⟨fun j => x3 (Fin.natAdd r j), ?_, fun j hj => ⟨fun l hl => ?_, ?_⟩⟩
    · rw [map_aeval_prependZerosSubstitution, map_aeval_prependZerosSubstitution, map_aeval_prependZerosSubstitution, hx3, ← hx3e]
    · exact (hfil' j hj).1 _ (Fin.lt_def.mpr (by simp [Fin.lt_def.mp hl]))
    · simp only
      rw [(hfil' j hj).2, prependZeros_natAdd, prependZeros_natAdd]
  inv R _ _ x := by
    obtain ⟨x3, hx3, hfil⟩ := T.inv R (prependZeros x)
    have hlow : ∀ l : Fin (r + e), (l : ℕ) < r → x3 l = 0 := by
      refine apply_eq_zero_of_lt_of_filtration T (fun l => prependZeros x l = 0) x3 (fun l hl => prependZeros_apply_of_lt x l hl) (fun h => ?_) hfil
      have e1 : prependZeros (r := r) x = 0 := funext fun i => h i
      rw [e1, matrix_map_aeval_zero, one_mul] at hx3
      exact hx3
    have hx3e := eq_prependZeros_of_eq_zero x3 hlow
    refine ⟨fun j => x3 (Fin.natAdd r j), ?_, fun j hj l hl => ?_⟩
    · rw [map_aeval_prependZerosSubstitution, map_aeval_prependZerosSubstitution, ← hx3e]; exact hx3
    · exact hfil _ (prependZeros_eq_zero_of_lt_natAdd x j hj) _ (Fin.lt_def.mpr (by simp [Fin.lt_def.mp hl]))

theorem vanishingPrefixSubtower_points (R : Type u) [CommRing R] [Algebra κ R] :
    (vanishingPrefixSubtower T).points R = {g ∈ T.points R | ∀ l, aeval (entries g) (T.ξ (Fin.castAdd e l)) = 0} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    have hS : (vanishingPrefixSubtower T).S.map (aeval x) = T.S.map (aeval (prependZeros x)) := map_aeval_prependZerosSubstitution T x
    refine ⟨⟨prependZeros x, hS.symm⟩, fun l => ?_⟩
    beta_reduce
    rw [hS, aeval_coordinates_entries_map_aeval, prependZeros, Fin.append_left]
  · rintro ⟨⟨x, rfl⟩, hx⟩
    have hlow : ∀ l : Fin (r + e), (l : ℕ) < r → x l = 0 := fun l hl => by
      have := hx ⟨l, hl⟩
      beta_reduce at this
      rwa [aeval_coordinates_entries_map_aeval, show Fin.castAdd e ⟨(l : ℕ), hl⟩ = l from Fin.ext rfl] at this
    refine ⟨fun j => x (Fin.natAdd r j), ?_⟩
    have hS : (vanishingPrefixSubtower T).S.map (aeval (fun j => x (Fin.natAdd r j))) =
        T.S.map (aeval (prependZeros (fun j => x (Fin.natAdd r j)))) := map_aeval_prependZerosSubstitution T _
    beta_reduce
    rw [hS, ← eq_prependZeros_of_eq_zero x hlow]

end

end Desingularization.SemistableReduction.AdditivePolynomials.GenericUnitriangularMatrix
