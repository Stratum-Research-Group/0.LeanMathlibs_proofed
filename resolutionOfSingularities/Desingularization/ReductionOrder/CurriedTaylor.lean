import Desingularization.ReductionOrder.CoeffsMem
import Desingularization.ReductionOrder.SumExponentTaylor
import Desingularization.CompleteValuedFields.VanishesBelowDegree
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [CommRing P] {j : ℕ}

noncomputable def taylorCurried : MvPowerSeries (Fin j) P →+* MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P) :=
  (curryRingEquiv (σ := Fin j) (τ := Fin j) (R := P)).toRingHom.comp (taylorExpansion (σ := Fin j) (R := P)).toRingHom

lemma coeff_coeff_taylorCurried (f : MvPowerSeries (Fin j) P) (I J : Fin j →₀ ℕ) :
    coeff J (coeff I (taylorCurried f)) = prodChoose J I * coeff (J + I) f := by
  show coeff J (coeff I (curryRingEquiv (taylorExpansion f))) = _
  rw [coeff_coeff_curryRingEquiv, coeff_taylorExpansion]

lemma prodChoose_zero (J : Fin j →₀ ℕ) : prodChoose (R := P) J 0 = 1 := by simp [prodChoose]

lemma prodChoose_single (J : Fin j →₀ ℕ) (l : Fin j) : prodChoose (R := P) J (Finsupp.single l 1) = ((J l + 1 : ℕ) : P) := by
  classical
  rw [prodChoose, Finset.prod_eq_single l]
  · simp
  · intro b _ hb; rw [Finsupp.single_eq_of_ne hb]; simp
  · simp

lemma constantCoeff_taylorCurried (f : MvPowerSeries (Fin j) P) : constantCoeff (taylorCurried f) = f := by
  ext J
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_taylorCurried, prodChoose_zero, one_mul, add_zero]

lemma coeff_single_taylorCurried (f : MvPowerSeries (Fin j) P) (l : Fin j) :
    coeff (Finsupp.single l 1) (taylorCurried f) = MvPowerSeries.pderiv (R := P) l f := by
  ext J
  rw [coeff_coeff_taylorCurried, prodChoose_single, coeff_pderiv]; push_cast; ring

lemma taylorCurried_C (a : P) : taylorCurried (C a : MvPowerSeries (Fin j) P) = C (C a) := by
  ext I J
  rw [coeff_coeff_taylorCurried]
  classical
  rw [coeff_C, coeff_C]
  by_cases hI : I = 0
  · subst hI; rw [if_pos rfl, coeff_C, prodChoose_zero, one_mul, add_zero]
  · rw [if_neg hI, map_zero, if_neg, mul_zero]
    intro h; apply hI
    exact (add_eq_zero.1 h).2

end

section
open Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
variable {R : Type u} [CommRing R] {n : ℕ} {E : Fin n → MvPowerSeries (Fin n) R} {A B : Matrix (Fin n) (Fin n) R}

theorem constantCoeff_compInverse_eq_zero_and_subst_eq_X (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) :
    (∀ m, constantCoeff (compInverse E A B m) = 0) ∧ ∀ m, subst (compInverse E A B) (E m) = X m := by
  classical
  have hGj : ∀ j m, VanishesBelowDegree (j + 1) (compInverse E A B m - newtonIterate E A B (j + 1) m) := by
    intro j m K hK
    rw [map_sub, coeff_compInverse, coeff_newtonIterate_of_degree_lt hE0 hE1 K m (j + 1) (by omega), sub_self]
  have hG0 : ∀ m, constantCoeff (compInverse E A B m) = 0 := fun m => by
    have := hGj 0 m 0 (by simp)
    rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply] at this
    rw [this, constantCoeff_newtonIterate hE0 hE1]
  refine ⟨hG0, fun m => ?_⟩
  ext K
  set j := K.degree
  have h1 := vanishesBelowDegree_subst_sub (d := j) (m := 1) le_rfl hG0 (constantCoeff_newtonIterate hE0 hE1 (j + 1))
    (fun i => hGj j i) (E m) (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ)
    K (by omega)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1]
  have hE : E m = ∑ l, A m l • X l + nonlinearPart E A m := by simp [nonlinearPart]
  rw [hE, subst_sum_smul_X_add (constantCoeff_newtonIterate hE0 hE1 (j + 1))]
  have hX : X m = ∑ l, A m l • newtonIterate E A B (j + 2) l + subst (newtonIterate E A B (j + 1)) (nonlinearPart E A m) := by
    rw [newtonIterate_succ]
    simp only [newtonStep]
    rw [sum_smul_sum_smul_eq_of_mul_eq_one hAB (fun l' => X l' - subst (newtonIterate E A B (j + 1)) (nonlinearPart E A l')) m, sub_add_cancel]
  have hsum : ∑ l, coeff K (A m l • newtonIterate E A B (j + 1) l) = ∑ l, coeff K (A m l • newtonIterate E A B (j + 2) l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have := vanishesBelowDegree_newtonIterate_sub_succ hE0 hE1 (B := B) j l K (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [coeff_smul, coeff_smul, this]
  rw [hX, map_add, map_add, map_sum, map_sum, hsum]

lemma coeffsMem_compInverse (S : Subring R) (hE0 : ∀ m, constantCoeff (E m) = 0)
    (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l) (hE : ∀ m, CoeffsMem S (E m))
    (hA : ∀ m l, A m l ∈ S) (hB : ∀ m l, B m l ∈ S) (m : Fin n) : CoeffsMem S (compInverse E A B m) := by
  have hsq : ∀ k m, CoeffsMem S (newtonIterate E A B k m) := by
    intro k
    induction k with
    | zero => intro m; exact coeffsMem_zero
    | succ k ih =>
      intro m
      rw [newtonIterate_succ]
      simp only [newtonStep]
      refine coeffsMem_sum _ fun l _ => coeffsMem_smul (hB m l) (coeffsMem_sub (coeffsMem_X l) ?_)
      refine coeffsMem_subst (constantCoeff_newtonIterate hE0 hE1 k) ih ?_
      simp only [nonlinearPart]
      exact coeffsMem_sub (hE l) (coeffsMem_sum _ fun l' _ => coeffsMem_smul (hA l l') (coeffsMem_X l'))
  intro K
  rw [coeff_compInverse]
  exact hsq _ m K

end

end Desingularization.NilpotentDerivations.OrderIdeals
