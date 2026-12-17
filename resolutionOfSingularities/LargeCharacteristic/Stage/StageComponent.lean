import LargeCharacteristic.Stage.GradedLocal

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ} (st : AffineStage R r)

def AffineStage.stageComponent (x : st.algebra) (l : Fin r → ℤ) : st.algebra :=
  ⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded _ x.2 l⟩

variable {st}

theorem stageComponent_coe (x : st.algebra) (l : Fin r → ℤ) :
    (st.stageComponent x l : Laurent R r) = Laurent.monomial l ((x : Laurent R r).coeff l) :=
  rfl

theorem stageComponent_isHomogeneousOfDegree (x : st.algebra) (l : Fin r → ℤ) :
    ((st.stageComponent x l : st.algebra) : Laurent R r).IsHomogeneousOfDegree l :=
  Laurent.monomial_isHomogeneousOfDegree _ _

theorem stageComponent_add (x y : st.algebra) (l : Fin r → ℤ) :
    st.stageComponent (x + y) l = st.stageComponent x l + st.stageComponent y l := by
  apply Subtype.ext
  simp [stageComponent_coe, Laurent.monomial, AddMonoidAlgebra.single_add]

theorem stageComponent_zero (l : Fin r → ℤ) : st.stageComponent 0 l = 0 := by
  apply Subtype.ext
  simp [stageComponent_coe, Laurent.monomial]

theorem stageComponent_sum {ι : Type*} (s : Finset ι) (f : ι → st.algebra) (l : Fin r → ℤ) :
    st.stageComponent (∑ t ∈ s, f t) l = ∑ t ∈ s, st.stageComponent (f t) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stageComponent_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, stageComponent_add, ih]

theorem stage_eq_sum_stageComponent (x : st.algebra) :
    x = ∑ l ∈ (x : Laurent R r).coeff.support, st.stageComponent x l := by
  classical
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  change _ = ∑ l ∈ (x : Laurent R r).coeff.support, Laurent.component (x : Laurent R r) l
  rw [← AddMonoidAlgebra.coeff_inj, AddMonoidAlgebra.coeff_sum]
  ext m
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_single,
    Finset.sum_apply']
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hm
    simp only [Finsupp.mem_support_iff, not_not] at hm
    simp [hm]

theorem exists_stageComponent_notMem {q : Ideal st.algebra}
    {s : st.algebra} (hs : s ∉ q) : ∃ μ, st.stageComponent s μ ∉ q := by
  by_contra h
  push Not at h
  apply hs
  rw [stage_eq_sum_stageComponent s]
  exact Ideal.sum_mem _ fun l _ => h l

theorem stageComponent_mem {J : Ideal st.algebra} (hJ : IsHomogeneousIdealOf J) {x : st.algebra}
    (hx : x ∈ J) (l : Fin r → ℤ) : st.stageComponent x l ∈ J :=
  hJ x hx l _

theorem stageComponent_mul_homogeneous (x y : st.algebra) {l : Fin r → ℤ}
    (hy : (y : Laurent R r).IsHomogeneousOfDegree l) (ν : Fin r → ℤ) :
    st.stageComponent (x * y) (ν + l) = st.stageComponent x ν * y := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, stageComponent_coe, stageComponent_coe, Subalgebra.coe_mul,
    eq_monomial_of_isHomogeneousOfDegree hy]
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_mul_single_apply, add_neg_cancel_right,
    AddMonoidAlgebra.single_mul_single]

theorem stageComponent_homogeneous_mul (a y : st.algebra) {ρ : Fin r → ℤ}
    (ha : (a : Laurent R r).IsHomogeneousOfDegree ρ) (ν : Fin r → ℤ) :
    st.stageComponent (a * y) ν = a * st.stageComponent y (ν - ρ) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, stageComponent_coe, stageComponent_coe, Subalgebra.coe_mul,
    eq_monomial_of_isHomogeneousOfDegree ha]
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single_mul_apply,
    AddMonoidAlgebra.single_mul_single, add_sub_cancel, neg_add_eq_sub]

theorem stageComponent_of_homogeneous {m : st.algebra} {D : Fin r → ℤ}
    (hm : (m : Laurent R r).IsHomogeneousOfDegree D) (ν : Fin r → ℤ) :
    st.stageComponent m ν = if ν = D then m else 0 := by
  classical
  apply Subtype.ext
  rw [stageComponent_coe]
  split_ifs with h
  · subst h
    exact (eq_monomial_of_isHomogeneousOfDegree hm).symm
  · rw [hm ν h]
    simp [Laurent.monomial]

theorem stageComponent_mul (a y : st.algebra) (ν : Fin r → ℤ) :
    st.stageComponent (a * y) ν = ∑ ρ ∈ (a : Laurent R r).coeff.support,
      st.stageComponent a ρ * st.stageComponent y (ν - ρ) := by
  conv_lhs => rw [stage_eq_sum_stageComponent a, Finset.sum_mul, stageComponent_sum]
  exact Finset.sum_congr rfl fun ρ _ =>
    stageComponent_homogeneous_mul _ _ (stageComponent_isHomogeneousOfDegree a ρ) ν

end LargeCharacteristic

end
