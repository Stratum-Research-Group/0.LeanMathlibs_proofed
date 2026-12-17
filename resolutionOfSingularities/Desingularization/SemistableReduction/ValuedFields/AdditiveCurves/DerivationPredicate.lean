import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormOfMinpoly
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeriesEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

section
variable {A M : Type u} [CommRing A] [CommRing M] (φ : A →+* M) (δ : A → M)

structure IsDerivation : Prop where
  add : ∀ x y, δ (x + y) = δ x + δ y
  mul : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x

variable {φ δ}

lemma IsDerivation.zero (h : IsDerivation φ δ) : δ 0 = 0 := by
  have := h.add 0 0
  simp at this
  exact this

lemma IsDerivation.one (h : IsDerivation φ δ) : δ 1 = 0 := by
  have := h.mul 1 1
  simp at this
  exact this

lemma IsDerivation.pow (h : IsDerivation φ δ) (y : A) (n : ℕ) : δ (y ^ n) = (n : M) * φ y ^ (n - 1) * δ y := by
  induction n with
  | zero => simp [h.one]
  | succ n ih =>
    rw [pow_succ, h.mul, ih]
    rcases n with _ | n
    · simp
    · simp only [map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

lemma IsDerivation.pow_char (h : IsDerivation φ δ) (p : ℕ) [CharP M p] (y : A) : δ (y ^ p) = 0 := by
  rw [h.pow]
  simp

lemma IsDerivation.sum (h : IsDerivation φ δ) {ι : Type*} (s : Finset ι) (f : ι → A) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

lemma IsDerivation.prod_zero (h : IsDerivation φ δ) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, δ (f i) = 0) : δ (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h.mul, hf a (Finset.mem_insert_self a s),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    simp

lemma IsDerivation.eq_zero_of_vanishing {E : Type u} [NormedField E] {j p : ℕ} [Fact p.Prime] [CharP M p]
    {φ : E →+* M} {δ : E → M} (h : IsDerivation φ δ) {u : Fin j → E} (hu : IsOrthogonalBasis p u)
    (h0 : ∀ m, δ (u m) = 0) (x : E) : δ x = 0 := by
  obtain ⟨a, ha⟩ := hu.1 x
  rw [ha, h.sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [h.mul, h.pow_char p, h.prod_zero _ _ fun m _ => by rw [h.pow, h0]; simp]
  simp

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions
