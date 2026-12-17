import Mathlib
import Foliation.AllRanks.Local.GoodLocus.IsotropyActionOnConormal

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

def IsActionMatrix {c : ℕ} (f : Fin c → O) (Y : Derivation k O O) (M : Matrix (Fin c) (Fin c) O) : Prop :=
  ∀ i, Y (f i) - ∑ l, M i l * f l ∈ maximalIdeal O ^ 2

theorem residue_eq_of_sub_mem_maximalIdeal {a b : O} (h : a - b ∈ maximalIdeal O) : residue O a = residue O b := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact h

theorem residue_coeff_eq_of_isInvariantCotangentBasis {TT : Submodule O (Derivation k O O)} {c : ℕ} {f : Fin c → O} (hf : IsInvariantCotangentBasis TT f)
    {b b' : Fin c → O} (h : ∑ l, b l * f l - ∑ l, b' l * f l ∈ maximalIdeal O ^ 2) :
    ∀ l, residue O (b l) = residue O (b' l) := by
  intro l
  apply residue_eq_of_sub_mem_maximalIdeal
  have h2 : ∑ l, (b - b') l * f l ∈ maximalIdeal O ^ 2 := by
    have : ∑ l, (b - b') l * f l = ∑ l, b l * f l - ∑ l, b' l * f l := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [this]; exact h
  exact hf.2.2 _ h2 l

theorem isActionMatrix_residue_unique {TT : Submodule O (Derivation k O O)} {c : ℕ} {f : Fin c → O} (hf : IsInvariantCotangentBasis TT f)
    {Y : Derivation k O O} {M M' : Matrix (Fin c) (Fin c) O} (h1 : IsActionMatrix f Y M) (h2 : IsActionMatrix f Y M') :
    ∀ i l, residue O (M i l) = residue O (M' i l) := by
  intro i
  refine residue_coeff_eq_of_isInvariantCotangentBasis hf ?_
  have := sub_mem (h2 i) (h1 i)
  have e : Y (f i) - ∑ l, M' i l * f l - (Y (f i) - ∑ l, M i l * f l) =
      ∑ l, M i l * f l - ∑ l, M' i l * f l := by ring
  rw [e] at this; exact this

theorem isActionMatrix_add {c : ℕ} {f : Fin c → O} {Y Y' : Derivation k O O} {M M' : Matrix (Fin c) (Fin c) O}
    (h : IsActionMatrix f Y M) (h' : IsActionMatrix f Y' M') : IsActionMatrix f (Y + Y') (M + M') := by
  intro i
  have e : (Y + Y') (f i) - ∑ l, (M + M') i l * f l =
      (Y (f i) - ∑ l, M i l * f l) + (Y' (f i) - ∑ l, M' i l * f l) := by
    simp only [Derivation.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]; ring
  rw [e]; exact add_mem (h i) (h' i)

theorem isActionMatrix_smul {c : ℕ} {f : Fin c → O} {Y : Derivation k O O} {M : Matrix (Fin c) (Fin c) O}
    (h : IsActionMatrix f Y M) (r : O) : IsActionMatrix f (r • Y) (r • M) := by
  intro i
  have e : (r • Y) (f i) - ∑ l, (r • M) i l * f l = r * (Y (f i) - ∑ l, M i l * f l) := by
    simp only [Derivation.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
  rw [e]; exact Ideal.mul_mem_left _ _ (h i)

theorem isActionMatrix_zero {c : ℕ} {f : Fin c → O} : IsActionMatrix f (0 : Derivation k O O) 0 := by
  intro i; simp

theorem isActionMatrix_sum {c : ℕ} {f : Fin c → O} {ι : Type*} (s : Finset ι) {Y : ι → Derivation k O O}
    {M : ι → Matrix (Fin c) (Fin c) O} (h : ∀ j ∈ s, IsActionMatrix f (Y j) (M j)) :
    IsActionMatrix f (∑ j ∈ s, Y j) (∑ j ∈ s, M j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isActionMatrix_zero (f := f))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isActionMatrix_add (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isActionMatrix_zero_of_mem_maximalIdeal_smul (TT : Submodule O (Derivation k O O)) {c : ℕ} {f : Fin c → O}
    (hf : ∀ i, IsInvariantCotangentElt TT (f i)) {Z : Derivation k O O} (hZ : Z ∈ maximalIdeal O • TT) : IsActionMatrix f Z 0 := by
  intro i; simpa using maximalIdeal_smul_apply_mem_sq_of_isInvariantCotangentElt TT hZ (hf i)

theorem isActionMatrix_congr {c : ℕ} {f : Fin c → O} {Y Y' : Derivation k O O} {M : Matrix (Fin c) (Fin c) O}
    (TT : Submodule O (Derivation k O O)) (hf : ∀ i, IsInvariantCotangentElt TT (f i)) (h : IsActionMatrix f Y M)
    (hY : Y' - Y ∈ maximalIdeal O • TT) : IsActionMatrix f Y' M := by
  have := isActionMatrix_add h (isActionMatrix_zero_of_mem_maximalIdeal_smul TT hf hY)
  simpa using this

theorem isActionMatrix_lie {c : ℕ} {f : Fin c → O} (hfm : ∀ i, f i ∈ maximalIdeal O) {Y Y' : Derivation k O O}
    (hY : ∀ g, Y g ∈ maximalIdeal O) (hY' : ∀ g, Y' g ∈ maximalIdeal O) {M M' : Matrix (Fin c) (Fin c) O}
    (h : IsActionMatrix f Y M) (h' : IsActionMatrix f Y' M') : IsActionMatrix f ⁅Y, Y'⁆ (M' * M - M * M') := by

  have key : ∀ (Y Y' : Derivation k O O) (M M' : Matrix (Fin c) (Fin c) O), (∀ g, Y g ∈ maximalIdeal O) →
      IsActionMatrix f Y M → IsActionMatrix f Y' M' → ∀ i, Y (Y' (f i)) - ∑ m, (M' * M) i m * f m ∈ maximalIdeal O ^ 2 := by
    intro Y Y' M M' hY h h' i
    have e : Y (Y' (f i)) - ∑ m, (M' * M) i m * f m =
        Y (Y' (f i) - ∑ l, M' i l * f l) + ∑ l, (Y (M' i l * f l) - M' i l * Y (f l)) +
          ∑ l, M' i l * (Y (f l) - ∑ m, M l m * f m) := by
      simp only [map_sub, map_sum, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Matrix.mul_apply,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun x y => M' i y * (M y x * f x))]
      ring
    rw [e]
    refine add_mem (add_mem (derivation_mem_sq_of_mem_sq_of_maps_to_maximalIdeal Y hY (h' i)) (sum_mem fun l _ => ?_))
      (sum_mem fun l _ => Ideal.mul_mem_left _ _ (h l))
    exact derivation_mul_sub_mul_mem_sq Y hY _ (hfm l)
  intro i
  have e : ⁅Y, Y'⁆ (f i) - ∑ l, (M' * M - M * M') i l * f l =
      (Y (Y' (f i)) - ∑ m, (M' * M) i m * f m) - (Y' (Y (f i)) - ∑ m, (M * M') i m * f m) := by
    simp only [Derivation.commutator_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
  rw [e]
  exact sub_mem (key Y Y' M M' hY h h' i) (key Y' Y M' M hY' h' h i)

theorem exists_isActionMatrix {TT : Submodule O (Derivation k O O)} (hinv : IsInvolutive TT) {c : ℕ}
    {f : Fin c → O} (hf : IsInvariantCotangentBasis TT f) {Y : Derivation k O O} (hY : IsSingularDerivationIn TT Y) :
    ∃ M : Matrix (Fin c) (Fin c) O, IsActionMatrix f Y M := by
  choose b hb using fun i => hf.2.1 _ (isInvariantCotangentElt_apply_of_isSingularDerivationIn TT hinv hY (hf.1 i))
  exact ⟨Matrix.of b, fun i => hb i⟩

end Foliation.AllRanks.Local.GoodLocus
