import Mathlib
namespace Desingularization.FunctorialResolution.OrbitSeparation

open Matrix

noncomputable section

abbrev Letter (r : ℕ) : Type := Option (Fin r × Fin r)

abbrev Word (r d : ℕ) : Type := Fin d → Letter r

variable {r d : ℕ} {D : Type*} [CommRing D]

def letterValue (h : Matrix (Fin r) (Fin r) D) : Letter r → D
  | none => 1
  | some ab => h ab.1 ab.2

def wordValue (h : Matrix (Fin r) (Fin r) D) (α : Word r d) : D := ∏ l, letterValue h (α l)

def letterMatrix (M : Matrix (Fin r) (Fin r) D) : Matrix (Letter r) (Letter r) D := fun b a =>
  match b, a with
  | none, none => 1
  | some b, some a => if b.1 = a.1 then M b.2 a.2 else 0
  | none, some _ => 0
  | some _, none => 0

def wordMatrix (M : Matrix (Fin r) (Fin r) D) : Matrix (Word r d) (Word r d) D := fun β α => ∏ l, letterMatrix M (β l) (α l)

lemma letterValue_mul (h M : Matrix (Fin r) (Fin r) D) (a : Letter r) : letterValue (h * M) a = ∑ b, letterMatrix M b a * letterValue h b := by
  rcases a with _ | ⟨i, j⟩
  · simp [letterValue, letterMatrix, Fintype.sum_option]
  · simp [letterValue, letterMatrix, Fintype.sum_option, Matrix.mul_apply, Fintype.sum_prod_type,
      ite_mul, Finset.sum_ite_eq', mul_comm]

lemma wordValue_mul (h M : Matrix (Fin r) (Fin r) D) (α : Word r d) :
    wordValue (h * M) α = ∑ β, wordMatrix M β α * wordValue h β := by
  simp only [wordValue, letterValue_mul, wordMatrix]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

lemma letterMatrix_mul (M M' : Matrix (Fin r) (Fin r) D) : letterMatrix (M * M') = letterMatrix M * letterMatrix M' := by
  ext b a
  rcases b with _ | ⟨i, k⟩ <;> rcases a with _ | ⟨i', k'⟩ <;>
    simp [letterMatrix, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type]

lemma letterMatrix_one : letterMatrix (1 : Matrix (Fin r) (Fin r) D) = 1 := by
  ext b a
  rcases b with _ | ⟨i, k⟩ <;> rcases a with _ | ⟨i', k'⟩ <;>
    simp [letterMatrix, Matrix.one_apply]
  by_cases h : i = i' <;> simp [h]

lemma wordMatrix_mul (M M' : Matrix (Fin r) (Fin r) D) : (wordMatrix (M * M') : Matrix (Word r d) (Word r d) D) = wordMatrix M * wordMatrix M' := by
  ext β α
  simp only [wordMatrix, Matrix.mul_apply, letterMatrix_mul]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

lemma wordMatrix_one : (wordMatrix (1 : Matrix (Fin r) (Fin r) D) : Matrix (Word r d) (Word r d) D) = 1 := by
  ext β α
  simp [wordMatrix, letterMatrix_one, Matrix.one_apply, Finset.prod_boole, funext_iff]

lemma letterMatrix_map {D' : Type*} [CommRing D'] (φ : D →+* D') (M : Matrix (Fin r) (Fin r) D) :
    (letterMatrix M).map φ = letterMatrix (M.map φ) := by
  ext b a
  rcases b with _ | ⟨i, k⟩ <;> rcases a with _ | ⟨i', k'⟩ <;> simp [letterMatrix]
  split_ifs <;> simp

lemma wordMatrix_map {D' : Type*} [CommRing D'] (φ : D →+* D') (M : Matrix (Fin r) (Fin r) D) :
    (wordMatrix M : Matrix (Word r d) (Word r d) D).map φ = wordMatrix (M.map φ) := by
  ext β α
  simp only [Matrix.map_apply, wordMatrix, map_prod, ← letterMatrix_map]

def wordDegree (α : Word r d) : ℕ := (Finset.univ.filter fun l => (α l).isSome = true).card

lemma wordDegree_le (α : Word r d) : wordDegree α ≤ d := by
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma wordMatrix_smul (c : D) (M : Matrix (Fin r) (Fin r) D) (β α : Word r d) :
    (wordMatrix (c • M) : Matrix (Word r d) (Word r d) D) β α = c ^ wordDegree α * wordMatrix M β α := by
  have key : ∀ b a : Letter r, letterMatrix (c • M) b a =
      (if (a.isSome = true) then c else 1) * letterMatrix M b a := by
    intro b a
    rcases b with _ | ⟨i, k⟩ <;> rcases a with _ | ⟨i', k'⟩ <;> simp [letterMatrix]
  simp only [wordMatrix, key, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, one_pow, mul_one, wordDegree]

variable (e' : Fin r → ℕ)

def letterWeight : Letter r → ℕ
  | none => 0
  | some ab => e' ab.1

def wordWeight (α : Word r d) : ℕ := ∑ l, letterWeight e' (α l)

lemma letterValue_diagonal_mul (v : D) (h : Matrix (Fin r) (Fin r) D) (a : Letter r) :
    letterValue (diagonal (fun i => v ^ e' i) * h) a = v ^ letterWeight e' a * letterValue h a := by
  rcases a with _ | ⟨i, j⟩
  · simp [letterValue, letterWeight]
  · simp [letterValue, letterWeight, Matrix.diagonal_mul]

lemma wordValue_diagonal_mul (v : D) (h : Matrix (Fin r) (Fin r) D) (α : Word r d) :
    wordValue (diagonal (fun i => v ^ e' i) * h) α = v ^ wordWeight e' α * wordValue h α := by
  simp only [wordValue, wordWeight, letterValue_diagonal_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

lemma letterWeight_eq_of_letterMatrix_ne_zero (M : Matrix (Fin r) (Fin r) D) (b a : Letter r) (h : letterMatrix M b a ≠ 0) : letterWeight e' b = letterWeight e' a := by
  rcases b with _ | ⟨i, k⟩ <;> rcases a with _ | ⟨i', k'⟩
  · rfl
  · exact absurd rfl h
  · exact absurd rfl h
  · simp only [letterMatrix] at h
    split_ifs at h with hi
    · simp only [letterWeight]; exact congrArg e' hi
    · exact absurd rfl h

lemma wordWeight_eq_of_wordMatrix_ne_zero (M : Matrix (Fin r) (Fin r) D) (β α : Word r d) (h : (wordMatrix M : Matrix (Word r d) (Word r d) D) β α ≠ 0) :
    wordWeight e' β = wordWeight e' α := by
  unfold wordWeight
  refine Finset.sum_congr rfl fun l _ => letterWeight_eq_of_letterMatrix_ne_zero e' M _ _ ?_
  intro hl
  exact h (Finset.prod_eq_zero (Finset.mem_univ l) hl)

variable {P : ℕ}

def wordActionOnPairs (M : Matrix (Fin r) (Fin r) D) : Matrix (Fin P × Word r d) (Fin P × Word r d) D :=
  fun i j => if i.1 = j.1 then wordMatrix M i.2 j.2 else 0

def weightActionOnPairs (v : D) : Matrix (Fin P × Word r d) (Fin P × Word r d) D := diagonal fun i => v ^ wordWeight e' i.2

def weightedWordActionOnPairs (M : Matrix (Fin r) (Fin r) D) (v : D) : Matrix (Fin P × Word r d) (Fin P × Word r d) D :=
  wordActionOnPairs M * weightActionOnPairs e' v

private lemma wordActionOnPairs_eq_kronecker (M : Matrix (Fin r) (Fin r) D) :
    (wordActionOnPairs M : Matrix (Fin P × Word r d) _ D) =
      Matrix.kroneckerMap (fun x y => x * y) (1 : Matrix (Fin P) (Fin P) D) (wordMatrix M) := by
  ext ⟨p, β⟩ ⟨q, α⟩
  simp [wordActionOnPairs, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma wordActionOnPairs_mul (M M' : Matrix (Fin r) (Fin r) D) :
    (wordActionOnPairs (M * M') : Matrix (Fin P × Word r d) _ D) = wordActionOnPairs M * wordActionOnPairs M' := by
  rw [wordActionOnPairs_eq_kronecker, wordActionOnPairs_eq_kronecker,
    wordActionOnPairs_eq_kronecker, wordMatrix_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

lemma wordActionOnPairs_one : (wordActionOnPairs (1 : Matrix (Fin r) (Fin r) D) : Matrix (Fin P × Word r d) _ D) = 1 := by
  rw [wordActionOnPairs_eq_kronecker, wordMatrix_one, Matrix.one_kronecker_one]

lemma wordActionOnPairs_map {D' : Type*} [CommRing D'] (φ : D →+* D') (M : Matrix (Fin r) (Fin r) D) :
    (wordActionOnPairs M : Matrix (Fin P × Word r d) _ D).map φ = wordActionOnPairs (M.map φ) := by
  ext i j
  simp only [Matrix.map_apply, wordActionOnPairs]
  split_ifs <;> simp [← wordMatrix_map]

lemma weightActionOnPairs_mul (v v' : D) : (weightActionOnPairs e' (v * v') : Matrix (Fin P × Word r d) _ D) = weightActionOnPairs e' v * weightActionOnPairs e' v' := by
  simp [weightActionOnPairs, Matrix.diagonal_mul_diagonal, mul_pow]

lemma weightActionOnPairs_one : (weightActionOnPairs e' (1 : D) : Matrix (Fin P × Word r d) _ D) = 1 := by
  simp [weightActionOnPairs]

lemma wordActionOnPairs_weightActionOnPairs_comm (M : Matrix (Fin r) (Fin r) D) (v : D) :
    (wordActionOnPairs M : Matrix (Fin P × Word r d) _ D) * weightActionOnPairs e' v = weightActionOnPairs e' v * wordActionOnPairs M := by
  ext i j
  simp only [weightActionOnPairs, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : (wordActionOnPairs M : Matrix (Fin P × Word r d) _ D) i j = 0
  · simp [h]
  · have hw : wordWeight e' i.2 = wordWeight e' j.2 := by
      simp only [wordActionOnPairs] at h
      split_ifs at h with h1
      · exact wordWeight_eq_of_wordMatrix_ne_zero e' M _ _ h
      · exact absurd rfl h
    rw [hw, mul_comm]

lemma weightedWordActionOnPairs_mul (M M' : Matrix (Fin r) (Fin r) D) (v v' : D) :
    (weightedWordActionOnPairs e' (M * M') (v * v') : Matrix (Fin P × Word r d) _ D) = weightedWordActionOnPairs e' M v * weightedWordActionOnPairs e' M' v' := by
  simp only [weightedWordActionOnPairs, wordActionOnPairs_mul, weightActionOnPairs_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (weightActionOnPairs e' v), ← wordActionOnPairs_weightActionOnPairs_comm,
    Matrix.mul_assoc]

lemma weightedWordActionOnPairs_one : (weightedWordActionOnPairs e' (1 : Matrix (Fin r) (Fin r) D) 1 : Matrix (Fin P × Word r d) _ D) = 1 := by
  simp [weightedWordActionOnPairs, wordActionOnPairs_one, weightActionOnPairs_one]

private lemma letterMatrix_isDiag_of (M : Matrix (Fin r) (Fin r) D) (hM : M.IsDiag) :
    (letterMatrix M).IsDiag := by
  intro b a hba
  rcases b with _ | ⟨i, k⟩ <;> rcases a with _ | ⟨i', k'⟩
  · exact absurd rfl hba
  · rfl
  · rfl
  · simp only [letterMatrix]
    split_ifs with h
    · apply hM
      rintro rfl
      exact hba (by simp_all)
    · rfl

private lemma wordMatrix_isDiag_of (M : Matrix (Fin r) (Fin r) D) (hM : M.IsDiag) :
    (wordMatrix M : Matrix (Word r d) (Word r d) D).IsDiag := by
  intro β α h
  obtain ⟨l, hl⟩ := Function.ne_iff.mp h
  show ∏ l, letterMatrix M (β l) (α l) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ l) (letterMatrix_isDiag_of M hM hl)

private lemma wordActionOnPairs_isDiag_of (M : Matrix (Fin r) (Fin r) D) (hM : M.IsDiag) :
    (wordActionOnPairs M : Matrix (Fin P × Word r d) _ D).IsDiag := by
  intro i j hij
  simp only [wordActionOnPairs]
  split_ifs with h
  · exact wordMatrix_isDiag_of M hM (fun h2 => hij (Prod.ext h h2))
  · rfl

lemma weightedWordActionOnPairs_isDiag (M : Matrix (Fin r) (Fin r) D) (hM : M.IsDiag) (v : D) :
    (weightedWordActionOnPairs e' M v : Matrix (Fin P × Word r d) _ D).IsDiag := by
  intro i j hij
  simp only [weightedWordActionOnPairs, weightActionOnPairs, Matrix.mul_diagonal]
  rw [wordActionOnPairs_isDiag_of M hM hij, zero_mul]

lemma wordValue_diagonal_mul_mul (v : D) (h M : Matrix (Fin r) (Fin r) D) (α : Word r d) :
    wordValue (diagonal (fun i => v ^ e' i) * h * M) α = ∑ β, wordMatrix M β α * v ^ wordWeight e' α * wordValue h β := by
  rw [wordValue_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [wordValue_diagonal_mul]
  by_cases h : (wordMatrix M : Matrix (Word r d) (Word r d) D) β α = 0
  · simp [h]
  · rw [wordWeight_eq_of_wordMatrix_ne_zero e' M β α h]; ring

end

end Desingularization.FunctorialResolution.OrbitSeparation
