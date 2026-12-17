import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundGroupStructures
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration

variable {m : ℕ} (mo : MonomialOrder (Fin m)) (R : Type u) [CommRing R]

noncomputable def le (δ : mo.syn) : Submodule R (MvPolynomial (Fin m) R) := restrictSupport R {α | mo.toSyn α ≤ δ}

noncomputable def lt (δ : mo.syn) : Submodule R (MvPolynomial (Fin m) R) := restrictSupport R {α | mo.toSyn α < δ}

variable {mo R}

theorem mem_filtrationLe {δ : mo.syn} {x : MvPolynomial (Fin m) R} :
    x ∈ le mo R δ ↔ ∀ α ∈ x.support, mo.toSyn α ≤ δ := by
  unfold le
  rw [mem_restrictSupport_iff]
  exact ⟨fun h α hα => h hα, fun h α hα => h α hα⟩

theorem mem_filtrationLt {δ : mo.syn} {x : MvPolynomial (Fin m) R} :
    x ∈ lt mo R δ ↔ ∀ α ∈ x.support, mo.toSyn α < δ := by
  unfold lt
  rw [mem_restrictSupport_iff]
  exact ⟨fun h α hα => h hα, fun h α hα => h α hα⟩

theorem filtrationLt_le_filtrationLe {δ : mo.syn} {x : MvPolynomial (Fin m) R} (h : x ∈ lt mo R δ) : x ∈ le mo R δ :=
  mem_filtrationLe.2 fun α hα => (mem_filtrationLt.1 h α hα).le

theorem filtrationLe_mono {δ δ' : mo.syn} (hd : δ ≤ δ') {x : MvPolynomial (Fin m) R} (h : x ∈ le mo R δ) :
    x ∈ le mo R δ' := mem_filtrationLe.2 fun α hα => (mem_filtrationLe.1 h α hα).trans hd

theorem filtrationLt_mono {δ δ' : mo.syn} (hd : δ ≤ δ') {x : MvPolynomial (Fin m) R} (h : x ∈ lt mo R δ) :
    x ∈ lt mo R δ' := mem_filtrationLt.2 fun α hα => (mem_filtrationLt.1 h α hα).trans_le hd

theorem filtrationLe_le_filtrationLt {δ δ' : mo.syn} (hd : δ < δ') {x : MvPolynomial (Fin m) R} (h : x ∈ le mo R δ) :
    x ∈ lt mo R δ' := mem_filtrationLt.2 fun α hα => (mem_filtrationLe.1 h α hα).trans_lt hd

theorem coeff_eq_zero_of_mem_filtrationLt {δ : mo.syn} {x : MvPolynomial (Fin m) R} (h : x ∈ lt mo R δ) {β : Fin m →₀ ℕ}
    (hβ : δ ≤ mo.toSyn β) : x.coeff β = 0 := by
  by_contra hc
  exact absurd (mem_filtrationLt.1 h β (mem_support_iff.2 hc)) (not_lt.2 hβ)

theorem mul_mem_filtrationLe {δ δ' : mo.syn} {x y : MvPolynomial (Fin m) R} (hx : x ∈ le mo R δ)
    (hy : y ∈ le mo R δ') : x * y ∈ le mo R (δ + δ') := by
  classical
  refine mem_filtrationLe.2 fun α hα => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul x y hα)
  rw [map_add]
  exact add_le_add (mem_filtrationLe.1 hx a ha) (mem_filtrationLe.1 hy b hb)

theorem mul_mem_filtrationLt {δ δ' : mo.syn} {x y : MvPolynomial (Fin m) R} (hx : x ∈ lt mo R δ)
    (hy : y ∈ le mo R δ') : x * y ∈ lt mo R (δ + δ') := by
  classical
  refine mem_filtrationLt.2 fun α hα => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul x y hα)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (mem_filtrationLt.1 hx a ha) (mem_filtrationLe.1 hy b hb)

theorem filtrationLe_map {R' : Type u} [CommRing R'] (f : R →+* R') {δ : mo.syn} {x : MvPolynomial (Fin m) R}
    (h : x ∈ le mo R δ) : map f x ∈ le mo R' δ :=
  mem_filtrationLe.2 fun α hα => mem_filtrationLe.1 h α (support_map_subset f x hα)

theorem monomial_mem_filtrationLe (α : Fin m →₀ ℕ) (c : R) : MvPolynomial.monomial α c ∈ le mo R (mo.toSyn α) := by
  classical
  refine mem_filtrationLe.2 fun β hβ => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hβ)]

theorem sub_mem_filtrationLt_of_mem_filtrationLe {δ : mo.syn} {x y : MvPolynomial (Fin m) R} (hx : x ∈ le mo R δ)
    (hy : y ∈ le mo R δ) (hc : ∀ β, mo.toSyn β = δ → x.coeff β = y.coeff β) : x - y ∈ lt mo R δ := by
  refine mem_filtrationLt.2 fun α hα => lt_of_le_of_ne ?_ fun he => ?_
  · classical
    rcases Finset.mem_of_subset (support_sub (Fin m) x y) hα |> Finset.mem_union.1 with h | h
    · exact mem_filtrationLe.1 hx α h
    · exact mem_filtrationLe.1 hy α h
  · rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, hc α he, sub_self] at hα
    exact hα rfl

def IsTriangular (mo : MonomialOrder (Fin m)) (g : Matrix (Fin m) (Fin m) R) (δ : mo.syn) (x : MvPolynomial (Fin m) R) : Prop :=
  x ∈ le mo R δ ∧ substitution g x - x ∈ lt mo R δ

theorem isTriangular_mul {g : Matrix (Fin m) (Fin m) R} {δ δ' : mo.syn} {x y : MvPolynomial (Fin m) R}
    (hx : IsTriangular mo g δ x) (hy : IsTriangular mo g δ' y) : IsTriangular mo g (δ + δ') (x * y) := by
  refine ⟨mul_mem_filtrationLe hx.1 hy.1, ?_⟩
  have e : substitution g (x * y) - x * y = (substitution g x - x) * (substitution g y - y) + (substitution g x - x) * y +
      (substitution g y - y) * x := by rw [map_mul]; ring
  rw [e]
  refine add_mem (add_mem (mul_mem_filtrationLt hx.2 (filtrationLt_le_filtrationLe hy.2)) (mul_mem_filtrationLt hx.2 hy.1)) ?_
  rw [add_comm δ]
  exact mul_mem_filtrationLt hy.2 hx.1

theorem isTriangular_one (g : Matrix (Fin m) (Fin m) R) : IsTriangular mo g 0 (1 : MvPolynomial (Fin m) R) := by
  refine ⟨?_, ?_⟩
  · rw [← C_1, ← monomial_zero']
    simpa using monomial_mem_filtrationLe (mo := mo) (0 : Fin m →₀ ℕ) (1 : R)
  · rw [map_one, sub_self]
    exact zero_mem _

theorem isTriangular_X {g : Matrix (Fin m) (Fin m) R} (hg : IsUpperTriangular g) (hmo : IsGoodOrder mo) (a : Fin m) :
    IsTriangular mo g (mo.toSyn (Finsupp.single a 1)) (X a) := by
  classical
  refine ⟨by rw [X]; exact monomial_mem_filtrationLe _ _, ?_⟩
  have e : substitution g (X a) = ∑ l, C (g a l) * X l := by simp [substitution]
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hg.1 a, C_1, one_mul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun l hl => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with h | h
  · rw [X, C_mul_monomial, mul_one]
    exact filtrationLe_le_filtrationLt (hmo l a h) (monomial_mem_filtrationLe _ _)
  · rw [hg.2 a l h, C_0, zero_mul]
    exact zero_mem _

theorem isTriangular_monomial {g : Matrix (Fin m) (Fin m) R} (hg : IsUpperTriangular g) (hmo : IsGoodOrder mo)
    (α : Fin m →₀ ℕ) : IsTriangular mo g (mo.toSyn α) (MvPolynomial.monomial α 1) := by
  induction α using Finsupp.induction with
  | zero => rw [map_zero, monomial_zero', C_1]; exact isTriangular_one g
  | single_add a b f _ _ ih =>
    have hp : ∀ k : ℕ, IsTriangular mo g (mo.toSyn (Finsupp.single a k)) (X a ^ k) := by
      intro k
      induction k with
      | zero => simpa using isTriangular_one (mo := mo) g
      | succ k ihk =>
        rw [pow_succ, Finsupp.single_add, map_add]
        exact isTriangular_mul ihk (isTriangular_X hg hmo a)
    rw [← mul_one (1 : R), ← monomial_mul, X_pow_eq_monomial.symm, map_add]
    exact isTriangular_mul (hp b) ih

theorem substitution_sub_self_mem_lt {g : Matrix (Fin m) (Fin m) R} (hg : IsUpperTriangular g) (hmo : IsGoodOrder mo) {δ : mo.syn}
    {x : MvPolynomial (Fin m) R} (hx : x ∈ le mo R δ) : substitution g x - x ∈ lt mo R δ := by
  classical
  rw [x.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun α hα => ?_
  have e : MvPolynomial.monomial α (x.coeff α) = x.coeff α • MvPolynomial.monomial α (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (filtrationLt_mono (mem_filtrationLe.1 hx α hα) (isTriangular_monomial hg hmo α).2)

theorem substitution_mem_le {g : Matrix (Fin m) (Fin m) R} (hg : IsUpperTriangular g) (hmo : IsGoodOrder mo) {δ : mo.syn}
    {x : MvPolynomial (Fin m) R} (hx : x ∈ le mo R δ) : substitution g x ∈ le mo R δ := by
  have h := add_mem (filtrationLt_le_filtrationLe (substitution_sub_self_mem_lt hg hmo hx)) hx
  rwa [sub_add_cancel] at h

theorem coeff_substitution_of_mem_le {g : Matrix (Fin m) (Fin m) R} (hg : IsUpperTriangular g) (hmo : IsGoodOrder mo)
    {β : Fin m →₀ ℕ} {x : MvPolynomial (Fin m) R} (hx : x ∈ le mo R (mo.toSyn β)) :
    (substitution g x).coeff β = x.coeff β := by
  have h := coeff_eq_zero_of_mem_filtrationLt (substitution_sub_self_mem_lt hg hmo hx) (le_refl (mo.toSyn β))
  rwa [AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] at h

theorem substitution_mul (g g' : Matrix (Fin m) (Fin m) R) :
    substitution (g * g') = (substitution g').comp (substitution g) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [substitution, aeval_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, algebraMap_eq]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem map_substitution {R' : Type u} [CommRing R'] (f : R →+* R') (g : Matrix (Fin m) (Fin m) R)
    (x : MvPolynomial (Fin m) R) : map f (substitution g x) = substitution (g.map f) (map f x) := by
  have h : (map f).comp (substitution g).toRingHom = (substitution (g.map f)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [substitution]
    · intro a; simp [substitution]
  exact congrArg (fun F : MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) R' => F x) h

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration
