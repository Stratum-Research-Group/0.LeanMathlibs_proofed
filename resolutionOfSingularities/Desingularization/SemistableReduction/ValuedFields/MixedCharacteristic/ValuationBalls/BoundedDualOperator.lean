import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.LagrangeInterpolation
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Polynomial

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

theorem derivation_pow_logDeriv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A) {t lam : A}
    (h : D t = lam * t) (m : ℕ) : D (t ^ m) = (m : A) * lam * t ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, h, smul_eq_mul, smul_eq_mul]
    push_cast; ring

theorem derivation_prod_logDeriv {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A) (t lam : ι → A)
    (h : ∀ j, D (t j) = lam j * t j) (m : ι → ℕ) (s : Finset ι) :
    D (∏ j ∈ s, t j ^ m j) = (∑ j ∈ s, (m j : A) * lam j) * ∏ j ∈ s, t j ^ m j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih, derivation_pow_logDeriv D (h a), smul_eq_mul,
      smul_eq_mul]
    ring

theorem ListProduct.list_prod {k K : Type*} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {g : K} {ε : ℝ≥0} {ι : Type*}
    (l : List ι) (S : ι → Module.End k K) (c : ι → k) (M : ι → ℝ≥0) (h : ∀ i ∈ l, ApproxEmbedding v g ε (S i) (c i) (M i)) :
    ApproxEmbedding v g ε (l.map S).prod (l.map c).prod (l.map M).prod := by
  induction l with
  | nil => simpa using ApproxEmbedding.one
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a (List.mem_cons_self)).mul (ih fun i hi => h i (List.mem_cons_of_mem a hi))

theorem eval_interpolate {F : Type*} [Field F] (p : ℕ) [CharP F p] {a b : ℕ} (ha : a < p) (hb : b < p) :
    Polynomial.eval (b : F) (lagrangeInterpolation F p a) = if a = b then 1 else 0 := by
  have hinj : Set.InjOn (fun j : ℕ => (j : F)) (Finset.range p : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x < p := by simpa using hx
    have hy' : y < p := by simpa using hy
    exact Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast F p).1 hxy) hx' hy'
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self hinj (Finset.mem_range.2 ha)
  · exact Lagrange.eval_basis_of_ne h (Finset.mem_range.2 hb)

structure BoundedDualData {F K : Type*} [Field F] [Field K] [Algebra F K] (v : Valuation K ℝ≥0) {n : ℕ}
    (D : Fin n → Derivation F K K) (t : Fin n → K) (E : ℝ≥0) : Prop where
  one_le : 1 ≤ E
  dual : ∀ i j, D i (t j) = (if i = j then 1 else 0) * t j
  bound : ∀ i x, v (D i x) ≤ E * v x
  ne : ∀ j, t j ≠ 0

noncomputable def monomial {K : Type*} [Field K] {n q : ℕ} (t : Fin n → K) (a : Fin n → Fin q) : K := ∏ j, t j ^ (a j : ℕ)

noncomputable def operator {F K : Type*} [Field F] [Field K] [Algebra F K] {n p : ℕ} (D : Fin n → Derivation F K K)
    (a : Fin n → Fin p) : Module.End F K :=
  ((List.finRange n).map fun i => aeval ((D i : K →ₗ[F] K)) (lagrangeInterpolation F p (a i))).prod

namespace BoundedDualData
variable {F K : Type*} [Field F] [Field K] [Algebra F K] {v : Valuation K ℝ≥0} {n : ℕ}
  {D : Fin n → Derivation F K K} {t : Fin n → K} {E : ℝ≥0} (H : BoundedDualData v D t E)
include H

theorem monomial_ne_zero {q : ℕ} (a : Fin n → Fin q) : monomial t a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (H.ne j)

theorem derivation_apply_monomial (i : Fin n) {q : ℕ} (a : Fin n → Fin q) : D i (monomial t a) = ((a i : ℕ) : K) * monomial t a := by
  rw [monomial, derivation_prod_logDeriv (D i) t (fun j => if i = j then 1 else 0) (H.dual i)]
  congr 1
  simp

variable (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p]

theorem derivation_apply_eigenvector (i : Fin n) (c : K) {q : ℕ} (b : Fin n → Fin q) :
    D i (c ^ p * monomial t b) = ((b i : ℕ) : F) • (c ^ p * monomial t b) := by
  have hp0 : (p : ℕ) • (c ^ (p - 1) • D i c) = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [Derivation.leibniz, H.derivation_apply_monomial, Derivation.leibniz_pow, hp0, smul_zero, add_zero, smul_eq_mul,
    Algebra.smul_def ((b i : ℕ) : F), map_natCast]
  ring

theorem operator_apply_prod (a b : Fin n → Fin p) {g : K} (hg : ∀ i, D i g = ((b i : ℕ) : F) • g) :
    ApproxEmbedding v g 0 (operator D a) (if a = b then 1 else 0) (E ^ ((p - 1) * n)) := by
  have hv : v ((p : ℕ) : K) < 1 := by rw [CharP.cast_eq_zero, map_zero]; exact one_pos
  have h := ListProduct.list_prod (v := v) (g := g) (ε := 0) (List.finRange n)
    (fun i => aeval ((D i : K →ₗ[F] K)) (lagrangeInterpolation F p (a i)))
    (fun i => Polynomial.eval (((b i : ℕ) : F)) (lagrangeInterpolation F p (a i))) (fun _ => E ^ (p - 1))
    (fun i _ => isApproxEigen_lagrange (T := fun i => (D i : K →ₗ[F] K)) (Fact.out : p.Prime) hv
      H.one_le (fun i x => H.bound i x) (i := i) (b := (b i : ℕ)) (by
        have : (D i : K →ₗ[F] K) g = D i g := rfl
        rw [this, hg i, sub_self, map_zero]; exact zero_le) (a i).2)
  rw [← Fin.prod_univ_def, ← Fin.prod_univ_def, Finset.prod_const, Finset.card_fin, ← pow_mul] at h
  have hc : (∏ i, Polynomial.eval (((b i : ℕ) : F)) (lagrangeInterpolation F p (a i))) = if a = b then 1 else 0 := by
    simp_rw [eval_interpolate p (a _).2 (b _).2]
    split_ifs with hab
    · subst hab; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hi (Fin.ext h))
  rw [hc] at h
  exact h

theorem operator_apply_eigenvector (a b : Fin n → Fin p) (c : K) :
    operator D a (c ^ p * monomial t b) = if a = b then c ^ p * monomial t b else 0 := by
  have h := (H.operator_apply_prod p a b (g := c ^ p * monomial t b) fun i => H.derivation_apply_eigenvector p i c b).app
  rw [zero_mul, zero_mul, nonpos_iff_eq_zero, map_eq_zero, sub_eq_zero] at h
  rw [h]
  split_ifs <;> simp

theorem operator_norm_le (a : Fin n → Fin p) (x : K) : v (operator D a x) ≤ E ^ ((p - 1) * n) * v x :=
  (H.operator_apply_prod p a a (g := 0) fun i => by simp).op x

theorem linearIndependent (c : (Fin n → Fin p) → K) (h : ∑ a, c a ^ p * monomial t a = 0) : c = 0 := by
  funext a
  have h1 := congrArg (operator D a) h
  rw [map_sum, map_zero] at h1
  simp_rw [H.operator_apply_eigenvector p] at h1
  rw [Finset.sum_ite_eq Finset.univ a, if_pos (Finset.mem_univ a)] at h1
  exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_right (H.monomial_ne_zero a))

end BoundedDualData

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
