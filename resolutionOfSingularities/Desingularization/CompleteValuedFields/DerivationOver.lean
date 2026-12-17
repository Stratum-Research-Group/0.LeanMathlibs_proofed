import Desingularization.CompleteValuedFields.NormSpectralValue
import Desingularization.CompleteValuedFields.EvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {A M : Type u} [CommRing A] [CommRing M] (φ : A →+* M) (δ : A → M)

structure IsDerivationOver : Prop where
  add : ∀ x y, δ (x + y) = δ x + δ y
  mul : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x

variable {φ δ}

lemma IsDerivationOver.map_zero (h : IsDerivationOver φ δ) : δ 0 = 0 := by
  have := h.add 0 0; simp at this; exact this

lemma IsDerivationOver.map_one (h : IsDerivationOver φ δ) : δ 1 = 0 := by
  have := h.mul 1 1; simp at this; exact this

lemma IsDerivationOver.map_pow (h : IsDerivationOver φ δ) (y : A) (n : ℕ) : δ (y ^ n) = (n : M) * φ y ^ (n - 1) * δ y := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    rw [pow_succ, h.mul, ih]
    rcases n with _ | n
    · simp
    · simp only [_root_.map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

lemma IsDerivationOver.map_pow_char (h : IsDerivationOver φ δ) (p : ℕ) [CharP M p] (y : A) : δ (y ^ p) = 0 := by
  rw [h.map_pow]; simp

lemma IsDerivationOver.map_sum (h : IsDerivationOver φ δ) {ι : Type*} (s : Finset ι) (f : ι → A) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

lemma IsDerivationOver.map_prod_eq_zero (h : IsDerivationOver φ δ) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, δ (f i) = 0) : δ (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h.mul, hf a (Finset.mem_insert_self a s),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    simp

lemma IsDerivationOver.eq_zero_of_isOrthonormalPBasis {E : Type u} [NormedField E] {j p : ℕ} [Fact p.Prime] [CharP M p]
    {φ : E →+* M} {δ : E → M} (h : IsDerivationOver φ δ) {u : Fin j → E} (hu : IsOrthonormalPBasis p u)
    (h0 : ∀ m, δ (u m) = 0) (x : E) : δ x = 0 := by
  obtain ⟨a, ha⟩ := hu.1 x
  rw [ha, h.map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [h.mul, h.map_pow_char p, h.map_prod_eq_zero _ _ fun m _ => by rw [h.map_pow, h0]; simp]
  simp

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents
