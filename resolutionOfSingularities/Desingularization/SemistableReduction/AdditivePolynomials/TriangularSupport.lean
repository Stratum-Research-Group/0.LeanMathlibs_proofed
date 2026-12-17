import Desingularization.SemistableReduction.AdditivePolynomials.UnipotentTowers
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TriangularEchelonReduction

variable {m : ℕ} (mo : MonomialOrder (Fin m)) (R : Type u) [CommRing R]

noncomputable def supportedLE (δ : mo.syn) : Submodule R (MvPolynomial (Fin m) R) := restrictSupport R {α | mo.toSyn α ≤ δ}

noncomputable def supportedLT (δ : mo.syn) : Submodule R (MvPolynomial (Fin m) R) := restrictSupport R {α | mo.toSyn α < δ}

variable {mo R}

theorem mem_supportedLE_iff {δ : mo.syn} {x : MvPolynomial (Fin m) R} :
    x ∈ supportedLE mo R δ ↔ ∀ α ∈ x.support, mo.toSyn α ≤ δ := by
  unfold supportedLE; rw [mem_restrictSupport_iff]; exact ⟨fun h α hα => h hα, fun h α hα => h α hα⟩

theorem mem_supportedLT_iff {δ : mo.syn} {x : MvPolynomial (Fin m) R} :
    x ∈ supportedLT mo R δ ↔ ∀ α ∈ x.support, mo.toSyn α < δ := by
  unfold supportedLT; rw [mem_restrictSupport_iff]; exact ⟨fun h α hα => h hα, fun h α hα => h α hα⟩

theorem mem_supportedLE_of_mem_supportedLT {δ : mo.syn} {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLT mo R δ) : x ∈ supportedLE mo R δ :=
  mem_supportedLE_iff.2 fun α hα => (mem_supportedLT_iff.1 h α hα).le

theorem mem_supportedLE_of_le {δ δ' : mo.syn} (hd : δ ≤ δ') {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLE mo R δ) :
    x ∈ supportedLE mo R δ' := mem_supportedLE_iff.2 fun α hα => (mem_supportedLE_iff.1 h α hα).trans hd

theorem mem_supportedLT_of_le {δ δ' : mo.syn} (hd : δ ≤ δ') {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLT mo R δ) :
    x ∈ supportedLT mo R δ' := mem_supportedLT_iff.2 fun α hα => (mem_supportedLT_iff.1 h α hα).trans_le hd

theorem mem_supportedLT_of_mem_supportedLE_of_lt {δ δ' : mo.syn} (hd : δ < δ') {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLE mo R δ) :
    x ∈ supportedLT mo R δ' := mem_supportedLT_iff.2 fun α hα => (mem_supportedLE_iff.1 h α hα).trans_lt hd

theorem coeff_eq_zero_of_mem_supportedLT {δ : mo.syn} {x : MvPolynomial (Fin m) R} (h : x ∈ supportedLT mo R δ) {β : Fin m →₀ ℕ}
    (hβ : δ ≤ mo.toSyn β) : x.coeff β = 0 := by
  by_contra hc
  exact absurd (mem_supportedLT_iff.1 h β (mem_support_iff.2 hc)) (not_lt.2 hβ)

theorem mul_mem_supportedLE {δ δ' : mo.syn} {x y : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R δ)
    (hy : y ∈ supportedLE mo R δ') : x * y ∈ supportedLE mo R (δ + δ') := by
  classical
  refine mem_supportedLE_iff.2 fun α hα => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul x y hα)
  rw [map_add]; exact add_le_add (mem_supportedLE_iff.1 hx a ha) (mem_supportedLE_iff.1 hy b hb)

theorem mul_mem_supportedLT {δ δ' : mo.syn} {x y : MvPolynomial (Fin m) R} (hx : x ∈ supportedLT mo R δ)
    (hy : y ∈ supportedLE mo R δ') : x * y ∈ supportedLT mo R (δ + δ') := by
  classical
  refine mem_supportedLT_iff.2 fun α hα => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul x y hα)
  rw [map_add]; exact add_lt_add_of_lt_of_le (mem_supportedLT_iff.1 hx a ha) (mem_supportedLE_iff.1 hy b hb)

theorem map_mem_supportedLE {R' : Type u} [CommRing R'] (f : R →+* R') {δ : mo.syn} {x : MvPolynomial (Fin m) R}
    (h : x ∈ supportedLE mo R δ) : map f x ∈ supportedLE mo R' δ :=
  mem_supportedLE_iff.2 fun α hα => mem_supportedLE_iff.1 h α (support_map_subset f x hα)

theorem monomial_mem_supportedLE (α : Fin m →₀ ℕ) (c : R) : monomial α c ∈ supportedLE mo R (mo.toSyn α) := by
  classical
  refine mem_supportedLE_iff.2 fun β hβ => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hβ)]

theorem sub_mem_supportedLT_of_coeff_eq {δ : mo.syn} {x y : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R δ)
    (hy : y ∈ supportedLE mo R δ) (hc : ∀ β, mo.toSyn β = δ → x.coeff β = y.coeff β) : x - y ∈ supportedLT mo R δ := by
  refine mem_supportedLT_iff.2 fun α hα => lt_of_le_of_ne ?_ fun he => ?_
  · classical
    rcases Finset.mem_of_subset (support_sub (Fin m) x y) hα |> Finset.mem_union.1 with h | h
    · exact mem_supportedLE_iff.1 hx α h
    · exact mem_supportedLE_iff.1 hy α h
  · rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, hc α he, sub_self] at hα; exact hα rfl

def IsTriangularAt (mo : MonomialOrder (Fin m)) (g : Matrix (Fin m) (Fin m) R) (δ : mo.syn) (x : MvPolynomial (Fin m) R) : Prop :=
  x ∈ supportedLE mo R δ ∧ linearSubst g x - x ∈ supportedLT mo R δ

theorem isTriangularAt_mul {g : Matrix (Fin m) (Fin m) R} {δ δ' : mo.syn} {x y : MvPolynomial (Fin m) R}
    (hx : IsTriangularAt mo g δ x) (hy : IsTriangularAt mo g δ' y) : IsTriangularAt mo g (δ + δ') (x * y) := by
  refine ⟨mul_mem_supportedLE hx.1 hy.1, ?_⟩
  have e : linearSubst g (x * y) - x * y = (linearSubst g x - x) * (linearSubst g y - y) + (linearSubst g x - x) * y +
      (linearSubst g y - y) * x := by rw [map_mul]; ring
  rw [e]
  refine add_mem (add_mem (mul_mem_supportedLT hx.2 (mem_supportedLE_of_mem_supportedLT hy.2)) (mul_mem_supportedLT hx.2 hy.1)) ?_
  rw [add_comm δ]; exact mul_mem_supportedLT hy.2 hx.1

theorem isTriangularAt_one (g : Matrix (Fin m) (Fin m) R) : IsTriangularAt mo g 0 (1 : MvPolynomial (Fin m) R) := by
  refine ⟨?_, ?_⟩
  · rw [← C_1, ← monomial_zero']; simpa using monomial_mem_supportedLE (mo := mo) (0 : Fin m →₀ ℕ) (1 : R)
  · rw [map_one, sub_self]; exact zero_mem _

theorem isTriangularAt_X {g : Matrix (Fin m) (Fin m) R} (hg : IsUnitriangular g) (hmo : IsIncreasingOnVariables mo) (a : Fin m) :
    IsTriangularAt mo g (mo.toSyn (Finsupp.single a 1)) (X a) := by
  classical
  refine ⟨by rw [X]; exact monomial_mem_supportedLE _ _, ?_⟩
  have e : linearSubst g (X a) = ∑ l, C (g a l) * X l := by simp [linearSubst]
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hg.1 a, C_1, one_mul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun l hl => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with h | h
  · rw [X, C_mul_monomial, mul_one]
    exact mem_supportedLT_of_mem_supportedLE_of_lt (hmo l a h) (monomial_mem_supportedLE _ _)
  · rw [hg.2 a l h, C_0, zero_mul]; exact zero_mem _

theorem isTriangularAt_monomial {g : Matrix (Fin m) (Fin m) R} (hg : IsUnitriangular g) (hmo : IsIncreasingOnVariables mo)
    (α : Fin m →₀ ℕ) : IsTriangularAt mo g (mo.toSyn α) (monomial α 1) := by
  induction α using Finsupp.induction with
  | zero => rw [map_zero, monomial_zero', C_1]; exact isTriangularAt_one g
  | single_add a b f _ _ ih =>
    have hp : ∀ k : ℕ, IsTriangularAt mo g (mo.toSyn (Finsupp.single a k)) (X a ^ k) := by
      intro k
      induction k with
      | zero => simpa using isTriangularAt_one (mo := mo) g
      | succ k ihk =>
        rw [pow_succ, Finsupp.single_add, map_add]; exact isTriangularAt_mul ihk (isTriangularAt_X hg hmo a)
    rw [← mul_one (1 : R), ← monomial_mul, X_pow_eq_monomial.symm, map_add]
    exact isTriangularAt_mul (hp b) ih

theorem linearSubst_sub_self_mem_supportedLT {g : Matrix (Fin m) (Fin m) R} (hg : IsUnitriangular g) (hmo : IsIncreasingOnVariables mo) {δ : mo.syn}
    {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R δ) : linearSubst g x - x ∈ supportedLT mo R δ := by
  classical
  rw [x.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun α hα => ?_
  have e : monomial α (x.coeff α) = x.coeff α • monomial α (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (mem_supportedLT_of_le (mem_supportedLE_iff.1 hx α hα) (isTriangularAt_monomial hg hmo α).2)

theorem linearSubst_mem_supportedLE {g : Matrix (Fin m) (Fin m) R} (hg : IsUnitriangular g) (hmo : IsIncreasingOnVariables mo) {δ : mo.syn}
    {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R δ) : linearSubst g x ∈ supportedLE mo R δ := by
  have := add_mem (mem_supportedLE_of_mem_supportedLT (linearSubst_sub_self_mem_supportedLT hg hmo hx)) hx
  rwa [sub_add_cancel] at this

theorem coeff_linearSubst_of_mem_supportedLE {g : Matrix (Fin m) (Fin m) R} (hg : IsUnitriangular g) (hmo : IsIncreasingOnVariables mo)
    {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLE mo R (mo.toSyn β)) :
    (linearSubst g x).coeff β = x.coeff β := by
  have := coeff_eq_zero_of_mem_supportedLT (linearSubst_sub_self_mem_supportedLT hg hmo hx) (le_refl (mo.toSyn β))
  rwa [AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] at this

theorem linearSubst_mul (g g' : Matrix (Fin m) (Fin m) R) :
    linearSubst (g * g') = (linearSubst g').comp (linearSubst g) := by
  apply MvPolynomial.algHom_ext; intro a
  simp only [linearSubst, aeval_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, algebraMap_eq]
  rw [Finset.sum_comm]; simp only [mul_assoc]

theorem map_linearSubst {R' : Type u} [CommRing R'] (f : R →+* R') (g : Matrix (Fin m) (Fin m) R)
    (x : MvPolynomial (Fin m) R) : map f (linearSubst g x) = linearSubst (g.map f) (map f x) := by
  have : (map f).comp (linearSubst g).toRingHom = (linearSubst (g.map f)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [linearSubst]
    · intro a; simp [linearSubst]
  exact congrArg (fun F : MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) R' => F x) this

end Desingularization.SemistableReduction.AdditivePolynomials.TriangularEchelonReduction
