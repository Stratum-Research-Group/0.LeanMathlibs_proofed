import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoefficientsInSubring
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwoVariableTaylor
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NonlinearPartOrder
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [CommRing P] {j : ℕ}

noncomputable def taylorCoeff : MvPowerSeries (Fin j) P →+* MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P) :=
  (curryEquiv (σ := Fin j) (τ := Fin j) (R := P)).toRingHom.comp (taylorSecondOrder (σ := Fin j) (R := P)).toRingHom

lemma coeff_taylorCoeff (f : MvPowerSeries (Fin j) P) (I J : Fin j →₀ ℕ) :
    coeff J (coeff I (taylorCoeff f)) = jacobianCoeff J I * coeff (J + I) f := by
  show coeff J (coeff I (curryEquiv (taylorSecondOrder f))) = _
  rw [curryEquiv_coeff, coeff_taylorTwoVar]

lemma mixedCoeff_zero (J : Fin j →₀ ℕ) : jacobianCoeff (R := P) J 0 = 1 := by simp [jacobianCoeff]

lemma mixedCoeff_single (J : Fin j →₀ ℕ) (l : Fin j) : jacobianCoeff (R := P) J (Finsupp.single l 1) = ((J l + 1 : ℕ) : P) := by
  classical
  rw [jacobianCoeff, Finset.prod_eq_single l]
  · simp
  · intro b _ hb
    rw [Finsupp.single_eq_of_ne hb]
    simp
  · simp

lemma constantCoeff_taylorCoeff (f : MvPowerSeries (Fin j) P) : constantCoeff (taylorCoeff f) = f := by
  ext J
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorCoeff, mixedCoeff_zero, one_mul, add_zero]

lemma coeff_single_taylorCoeff (f : MvPowerSeries (Fin j) P) (l : Fin j) :
    coeff (Finsupp.single l 1) (taylorCoeff f) = MvPowerSeries.pderiv (R := P) l f := by
  ext J
  rw [coeff_taylorCoeff, mixedCoeff_single, MvPowerSeries.coeff_pderiv]
  push_cast
  ring

lemma taylorCoeff_C (a : P) : taylorCoeff (C a : MvPowerSeries (Fin j) P) = C (C a) := by
  ext I J
  rw [coeff_taylorCoeff]
  classical
  rw [coeff_C, coeff_C]
  by_cases hI : I = 0
  · subst hI
    rw [if_pos rfl, coeff_C, mixedCoeff_zero, one_mul, add_zero]
  · rw [if_neg hI, map_zero, if_neg, mul_zero]
    intro h
    apply hI
    exact (add_eq_zero.1 h).2

end

section
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
variable {R : Type u} [CommRing R] {n : ℕ} {E : Fin n → MvPowerSeries (Fin n) R} {A B : Matrix (Fin n) (Fin n) R}

theorem inverse_spec (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) :
    (∀ m, constantCoeff (gInv E A B m) = 0) ∧ ∀ m, subst (gInv E A B) (E m) = X m := by
  classical
  have hGj : ∀ j m, order (j + 1) (gInv E A B m - square E A B (j + 1) m) := by
    intro j m K hK
    rw [_root_.map_sub, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes.coeff_inv, sequence_stable hE0 hE1 K m (j + 1) (by omega), sub_self]
  have hG0 : ∀ m, constantCoeff (gInv E A B m) = 0 := fun m => by
    have := hGj 0 m 0 (by simp)
    rw [_root_.map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply] at this
    rw [this, sequence_const hE0 hE1]
  refine ⟨hG0, fun m => ?_⟩
  ext K
  set j := K.degree
  have h1 := order_subst_sub (d := j) (m := 1) le_rfl hG0 (sequence_const hE0 hE1 (j + 1))
    (fun i => hGj j i) (E m) (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ)
    K (by omega)
  rw [_root_.map_sub, sub_eq_zero] at h1
  rw [h1]
  have hE : E m = ∑ l, A m l • X l + normLevel E A m := by simp [normLevel]
  rw [hE, subst_linear (sequence_const hE0 hE1 (j + 1))]
  have hX : X m = ∑ l, A m l • square E A B (j + 2) l + subst (square E A B (j + 1)) (normLevel E A m) := by
    rw [sequence_succ]
    simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes.psi]
    rw [matrix_linearCombination hAB (fun l' => X l' - subst (square E A B (j + 1)) (normLevel E A l')) m, sub_add_cancel]
  have hsum : ∑ l, coeff K (A m l • square E A B (j + 1) l) = ∑ l, coeff K (A m l • square E A B (j + 2) l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have := sequence_agree hE0 hE1 (B := B) j l K (by omega)
    rw [_root_.map_sub, sub_eq_zero] at this
    rw [coeff_smul, coeff_smul, this]
  rw [hX, map_add, map_add, map_sum, map_sum, hsum]

lemma mem_coeffsIn_inverse (S : Subring R) (hE0 : ∀ m, constantCoeff (E m) = 0)
    (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l) (hE : ∀ m, CoeffsMem S (E m))
    (hA : ∀ m l, A m l ∈ S) (hB : ∀ m l, B m l ∈ S) (m : Fin n) : CoeffsMem S (gInv E A B m) := by
  have hsq : ∀ k m, CoeffsMem S (square E A B k m) := by
    intro k
    induction k with
    | zero => intro m; exact mem_coeffsIn_zero
    | succ k ih =>
      intro m
      rw [sequence_succ]
      simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes.psi]
      refine mem_coeffsIn_sum _ fun l _ => mem_coeffsIn_smul (hB m l) (mem_coeffsIn_sub (mem_coeffsIn_X l) ?_)
      refine mem_coeffsIn_subst (sequence_const hE0 hE1 k) ih ?_
      simp only [normLevel]
      exact mem_coeffsIn_sub (hE l) (mem_coeffsIn_sum _ fun l' _ => mem_coeffsIn_smul (hA l l') (mem_coeffsIn_X l'))
  intro K
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes.coeff_inv]
  exact hsq _ m K

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
