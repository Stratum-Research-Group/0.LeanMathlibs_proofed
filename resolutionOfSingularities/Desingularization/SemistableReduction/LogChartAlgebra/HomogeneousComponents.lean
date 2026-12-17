import Desingularization.SemistableReduction.LogChartAlgebra.SupportedSubalgebra
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k : Type u} [Field k] {r c d : ℕ}

noncomputable def homogeneousComponent (m : Fin r → ℤ) (x : ModelRing k r c d) : ModelRing k r c d :=
  AddMonoidAlgebra.ofCoeff (x.coeff.filter fun t => t.1 = m)

theorem coeff_homogeneousComponent (m : Fin r → ℤ) (x : ModelRing k r c d) (t : ExponentMonoid r c d) :
    (homogeneousComponent m x).coeff t = if t.1 = m then x.coeff t else 0 := by
  simp [homogeneousComponent, Finsupp.filter_apply]

theorem homogeneousComponent_zero (m : Fin r → ℤ) : homogeneousComponent m (0 : ModelRing k r c d) = 0 := by
  ext t; simp [coeff_homogeneousComponent]

theorem homogeneousComponent_add (m : Fin r → ℤ) (x y : ModelRing k r c d) : homogeneousComponent m (x + y) = homogeneousComponent m x + homogeneousComponent m y := by
  ext t; simp only [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; split_ifs <;> simp

theorem homogeneousComponent_sum {ι : Type*} (s : Finset ι) (m : Fin r → ℤ) (f : ι → ModelRing k r c d) :
    homogeneousComponent m (∑ i ∈ s, f i) = ∑ i ∈ s, homogeneousComponent m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext t; simp [coeff_homogeneousComponent]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homogeneousComponent_add, ih]

def IsHomogeneous (m : Fin r → ℤ) (x : ModelRing k r c d) : Prop := ∀ t ∈ x.coeff.support, t.1 = m

theorem isHomogeneous_homogeneousComponent (m : Fin r → ℤ) (x : ModelRing k r c d) : IsHomogeneous m (homogeneousComponent m x) := by
  intro t ht
  rw [Finsupp.mem_support_iff, coeff_homogeneousComponent] at ht
  by_contra h; exact ht (if_neg h)

theorem isHomogeneous_mul {m m' : Fin r → ℤ} {x y : ModelRing k r c d} (hx : IsHomogeneous m x) (hy : IsHomogeneous m' y) :
    IsHomogeneous (m + m') (x * y) := by
  classical
  intro t ht
  obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset x y ht)
  simp [hx s hs, hy s' hs']

theorem isHomogeneous_one : IsHomogeneous (0 : Fin r → ℤ) (1 : ModelRing k r c d) := by
  intro t ht
  have := AddMonoidAlgebra.support_coeff_one_subset ht
  rw [Finset.mem_zero] at this; rw [this]; rfl

theorem isHomogeneous_pow {m : Fin r → ℤ} {x : ModelRing k r c d} (hx : IsHomogeneous m x) (n : ℕ) : IsHomogeneous (n • m) (x ^ n) := by
  induction n with
  | zero => simpa using isHomogeneous_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isHomogeneous_mul ih hx

theorem isHomogeneous_single (s : ExponentMonoid r c d) (a : k) : IsHomogeneous s.1 (AddMonoidAlgebra.single s a : ModelRing k r c d) := by
  intro t ht
  rw [AddMonoidAlgebra.coeff_single] at ht
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ht)]

theorem homogeneousComponent_of_isHomogeneous {m : Fin r → ℤ} {x : ModelRing k r c d} (hx : IsHomogeneous m x) : homogeneousComponent m x = x := by
  ext t; rw [coeff_homogeneousComponent]; split_ifs with h; · rfl
  by_contra h'; exact h (hx t (Finsupp.mem_support_iff.2 (Ne.symm h')))

theorem homogeneousComponent_eq_zero_of_isHomogeneous_ne {m m' : Fin r → ℤ} {x : ModelRing k r c d} (hx : IsHomogeneous m x) (h : m' ≠ m) : homogeneousComponent m' x = 0 := by
  ext t; rw [coeff_homogeneousComponent]; split_ifs with h1; swap; · rfl
  by_contra h'; exact h (h1 ▸ hx t (Finsupp.mem_support_iff.2 h'))

theorem homogeneousComponent_mul_isHomogeneous (x h : ModelRing k r c d) {dd : Fin r → ℤ} (hh : IsHomogeneous dd h) (m : Fin r → ℤ) :
    homogeneousComponent m (x * h) = homogeneousComponent (m - dd) x * h := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, homogeneousComponent_zero, homogeneousComponent_zero, zero_mul]
  | add x y hx hy => rw [add_mul, homogeneousComponent_add, hx, hy, homogeneousComponent_add, add_mul]
  | single s a =>
    by_cases hs : s.1 = m - dd
    · have h1 : homogeneousComponent (m - dd) (AddMonoidAlgebra.single s a) = AddMonoidAlgebra.single s a :=
        homogeneousComponent_of_isHomogeneous (hs ▸ isHomogeneous_single s a)
      rw [h1]
      apply homogeneousComponent_of_isHomogeneous
      have := isHomogeneous_mul (isHomogeneous_single s a) hh
      rw [hs] at this
      simpa using this
    · have h1 : homogeneousComponent (m - dd) (AddMonoidAlgebra.single s a) = 0 :=
        homogeneousComponent_eq_zero_of_isHomogeneous_ne (isHomogeneous_single s a) (Ne.symm hs)
      rw [h1, zero_mul]
      apply homogeneousComponent_eq_zero_of_isHomogeneous_ne (m := s.1 + dd)
      · exact isHomogeneous_mul (isHomogeneous_single s a) hh
      · intro h2; apply hs; rw [h2]; abel

section
variable {k : Type u} [Field k] {r c d : ℕ}

noncomputable def torusAction (i : Fin r) (u : kˣ) : ModelRing k r c d →ₐ[k] ModelRing k r c d :=
  AddMonoidAlgebra.lift k (ModelRing k r c d) (ExponentMonoid r c d)
    { toFun := fun t => AddMonoidAlgebra.single (Multiplicative.toAdd t)
        (((u ^ (Multiplicative.toAdd t).1 i : kˣ)) : k)
      map_one' := by rw [AddMonoidAlgebra.one_def]; simp
      map_mul' := fun s t => by rw [AddMonoidAlgebra.single_mul_single]; simp [zpow_add] }

theorem coeff_torusAction (i : Fin r) (u : kˣ) (x : ModelRing k r c d) (t : ExponentMonoid r c d) :
    (torusAction i u x).coeff t = ((u ^ t.1 i : kˣ) : k) * x.coeff t := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single s a =>
    rw [torusAction, AddMonoidAlgebra.lift_single]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : s = t
    · subst h; simp; ring
    · simp [h]

theorem exists_unit_zpow_ne_of_ne [Infinite k] {a b : Fin r → ℤ} (h : a ≠ b) :
    ∃ (i : Fin r) (u : kˣ), ((u ^ a i : kˣ) : k) ≠ ((u ^ b i : kˣ) : k) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  set n := (a i - b i).natAbs with hn
  have hn0 : 0 < n := Int.natAbs_pos.2 (sub_ne_zero.2 hi)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert (0 : k) (Polynomial.nthRoots n (1 : k)).toFinset)
  have hx0 : x ≠ 0 := fun h0 => hx (Finset.mem_insert.2 (Or.inl h0))
  refine ⟨i, Units.mk0 x hx0, fun heq => hx (Finset.mem_insert.2 (Or.inr ?_))⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn0]
  have h1 : (Units.mk0 x hx0) ^ (a i - b i) = 1 := by
    rw [zpow_sub, mul_inv_eq_one]; exact Units.ext heq
  have h2 : (Units.mk0 x hx0) ^ n = 1 := by
    rcases Int.natAbs_eq (a i - b i) with h3 | h3
    · rw [h3] at h1; exact_mod_cast h1
    · rw [h3, zpow_neg, inv_eq_one] at h1; exact_mod_cast h1
  have := congrArg Units.val h2
  simpa using this

theorem homogeneousComponent_of_torusAction_closed [Infinite k] (P : ModelRing k r c d → Prop) (hsub : ∀ x y, P x → P y → P (x - y))
    (hsmul : ∀ (a : k) x, P x → P (a • x)) (hsig : ∀ i u x, P x → P (torusAction i u x)) :
    ∀ x, P x → ∀ m, P (homogeneousComponent m x) := by
  classical
  intro x
  induction hn : (x.coeff.support.image Prod.fst).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro hx m
  by_cases hD : ∀ t ∈ x.coeff.support, t.1 = m
  · rwa [homogeneousComponent_of_isHomogeneous hD]
  push Not at hD
  obtain ⟨t0, ht0, hne⟩ := hD
  obtain ⟨i, u, hu⟩ := exists_unit_zpow_ne_of_ne (k := k) hne
  set ca : k := ((u ^ t0.1 i : kˣ) : k) with hca
  set y := torusAction i u x - ca • x with hy_def
  have hy : P y := hsub _ _ (hsig i u x hx) (hsmul ca x hx)
  have hcoef : ∀ t, y.coeff t = (((u ^ t.1 i : kˣ) : k) - ca) * x.coeff t := by
    intro t
    rw [hy_def, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_torusAction, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, sub_mul]
  have hsub' : y.coeff.support.image Prod.fst ⊆ (x.coeff.support.image Prod.fst).erase t0.1 := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
    rw [Finsupp.mem_support_iff, hcoef] at ht
    refine Finset.mem_erase.2 ⟨fun h => ht ?_, Finset.mem_image_of_mem _ ?_⟩
    · rw [h, ← hca, sub_self, zero_mul]
    · exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul ht)
  have hlt : (y.coeff.support.image Prod.fst).card < n := hn ▸
    lt_of_le_of_lt (Finset.card_le_card hsub') (Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem _ ht0))
  have hcy := ih _ hlt y rfl hy m
  have heq : homogeneousComponent m y = (((u ^ m i : kˣ) : k) - ca) • homogeneousComponent m x := by
    ext t
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_homogeneousComponent, hcoef]
    split_ifs with h
    · rw [h, smul_eq_mul]
    · simp
  have hne' : ((u ^ m i : kˣ) : k) - ca ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have := hsmul ((((u ^ m i : kˣ) : k) - ca)⁻¹) _ hcy
  rwa [heq, smul_smul, inv_mul_cancel₀ hne', one_smul] at this
end

section
variable {k : Type u} [Field k] {r c d : ℕ}

theorem homogeneousComponent_eq_zero_of_not_mem {Q' : AddSubmonoid (Fin r → ℤ)} {x : ModelRing k r c d}
    (hx : x ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) {m : Fin r → ℤ} (hm : m ∉ Q') : homogeneousComponent m x = 0 := by
  ext t
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · by_contra h'
    exact hm (h ▸ hx t (Finsupp.mem_support_iff.2 h'))
  · rfl

theorem torusAction_mem_supportedSubalgebra {Q' : AddSubmonoid (Fin r → ℤ)} (i : Fin r) (u : kˣ) {x : ModelRing k r c d}
    (hx : x ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d))) : torusAction i u x ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) := by
  intro t ht
  rw [Finsupp.mem_support_iff, coeff_torusAction] at ht
  exact hx t (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul ht))

theorem degree_mem_of_isIntegral_of_saturated [NoZeroDivisors (ModelRing k r c d)] {Q' : AddSubmonoid (Fin r → ℤ)}
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q' → a ∈ Q') {b : Fin r → ℤ} {z : ModelRing k r c d}
    (hz : IsHomogeneous b z) (hz0 : z ≠ 0) (hi : IsIntegral (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) z) : b ∈ Q' := by
  by_contra hb
  obtain ⟨p, hp, hpz⟩ := hi
  have key : homogeneousComponent (p.natDegree • b) (Polynomial.aeval z p) = z ^ p.natDegree := by
    rw [Polynomial.aeval_eq_sum_range, homogeneousComponent_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · rw [hp.coeff_natDegree, one_smul]; exact homogeneousComponent_of_isHomogeneous (isHomogeneous_pow hz _)
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [Algebra.smul_def (p.coeff i) (z ^ i), homogeneousComponent_mul_isHomogeneous _ _ (isHomogeneous_pow hz i)]
    rw [show algebraMap (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) (ModelRing k r c d) (p.coeff i) = (p.coeff i : ModelRing k r c d) from rfl,
      homogeneousComponent_eq_zero_of_not_mem (p.coeff i).2, zero_mul]
    intro hm
    apply hb
    refine hsat b (p.natDegree - i) (Nat.sub_pos_of_lt hi') ?_
    rwa [sub_nsmul b hi'.le]
  rw [Polynomial.eval₂_eq_eval_map] at hpz
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hpz, homogeneousComponent_zero] at key
  exact pow_ne_zero _ hz0 key.symm

theorem mem_supportedSubalgebra_of_isIntegral [Infinite k] [NoZeroDivisors (ModelRing k r c d)] {Q' : AddSubmonoid (Fin r → ℤ)}
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q' → a ∈ Q') {z : ModelRing k r c d}
    (hz : IsIntegral (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) z) : z ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) := by
  have hc := homogeneousComponent_of_torusAction_closed (fun x => IsIntegral (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) x)
    (fun x y hx hy => hx.sub hy)
    (fun a x hx => by
      have : a • x = algebraMap (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) (ModelRing k r c d)
          (algebraMap k (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) a) * x := by
        rw [Algebra.smul_def]; rfl
      rw [this]; exact isIntegral_algebraMap.mul hx)
    (fun i u x hx => by
      let f : (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) →+* (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) :=
        (torusAction i u : ModelRing k r c d →ₐ[k] ModelRing k r c d).toRingHom.restrict _ _ (fun y hy => torusAction_mem_supportedSubalgebra i u hy)
      exact IsIntegral.map_of_comp_eq f (torusAction i u : ModelRing k r c d →ₐ[k] ModelRing k r c d).toRingHom (by ext; rfl) hx)
    z hz
  intro t ht
  apply degree_mem_of_isIntegral_of_saturated hsat (isHomogeneous_homogeneousComponent t.1 z) _ (hc t.1)
  intro h0
  have := congrArg (fun x => x.coeff t) h0
  simp only [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  exact (Finsupp.mem_support_iff.1 ht) this
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
