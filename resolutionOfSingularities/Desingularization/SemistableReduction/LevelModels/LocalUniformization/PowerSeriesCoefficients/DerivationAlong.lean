import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpecializationToPolynomial
open MvPolynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u v w

variable {k : Type u} [CommRing k]

structure IsDerivationAlong {A : Type v} {M : Type w} [CommRing A] [Algebra k A] [CommRing M] [Algebra k M]
    (φ : A →ₐ[k] M) (D : A → M) : Prop where
  add : ∀ a b, D (a + b) = D a + D b
  leib : ∀ a b, D (a * b) = φ a * D b + φ b * D a
  const : ∀ c : k, D (algebraMap k A c) = 0

namespace IsDerivationAlong
variable {A : Type v} {M : Type w} [CommRing A] [Algebra k A] [CommRing M] [Algebra k M]
  {φ : A →ₐ[k] M} {D : A → M}

theorem map_zero (h : IsDerivationAlong φ D) : D 0 = 0 := by
  have := h.add 0 0
  rw [add_zero] at this
  linear_combination -this

theorem map_sum (h : IsDerivationAlong φ D) {ι : Type*} (s : Finset ι) (f : ι → A) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

theorem map_one (h : IsDerivationAlong φ D) : D 1 = 0 := by
  have := h.const 1
  rwa [_root_.map_one] at this

theorem map_aeval (h : IsDerivationAlong φ D) {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → A) (q : MvPolynomial ι k) :
    D (MvPolynomial.aeval v q) = ∑ i, φ (MvPolynomial.aeval v (pderiv i q)) * D (v i) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [h.const]
  | add p q hp hq => simp only [map_add, h.add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, h.leib, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, pderiv_X, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single n (fun b _ hb => by simp [Pi.single_apply, Ne.symm hb]) (by simp)]
      simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

end IsDerivationAlong
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
