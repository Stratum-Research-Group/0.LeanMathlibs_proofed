import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Stage.GradedLocal

noncomputable section

namespace LargeCharacteristic.Mixed

section PhaseOneSupportQsup

variable {R : Type*} [CommRing R] {r : ℕ} {S : Subalgebra R (Laurent R r)}

private theorem phaseOneSupport_qsup_homog_zero (l : Fin r → ℤ) :
    (0 : Laurent R r).IsHomogeneousOfDegree l := by
  intro m _
  simp

private theorem phaseOneSupport_qsup_homog_one :
    (1 : Laurent R r).IsHomogeneousOfDegree 0 := by
  rw [AddMonoidAlgebra.one_def]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

private theorem phaseOneSupport_qsup_homog_add {x y : Laurent R r} {l : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) (hy : y.IsHomogeneousOfDegree l) :
    (x + y).IsHomogeneousOfDegree l := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx m hm, hy m hm, add_zero]

private theorem phaseOneSupport_qsup_homog_neg {x : Laurent R r} {l : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) : (-x).IsHomogeneousOfDegree l := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hx m hm, neg_zero]

private theorem phaseOneSupport_qsup_component_isHomogeneous (x : Laurent R r) (l : Fin r → ℤ) :
    (Laurent.component x l).IsHomogeneousOfDegree l :=
  Laurent.monomial_isHomogeneousOfDegree _ _

private theorem phaseOneSupport_qsup_eq_sum_component (hS : IsGradedSubalgebra S) (x : S) :
    x = ∑ l ∈ (x : Laurent R r).coeff.support,
      (⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩ : S) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (x : Laurent R r)]
  rfl

section Graded

variable (n : Ideal S) [n.IsPrime] {D : Type*} [CommRing D] (π : S →+* D)
  {B : Type*} [CommRing B] [Algebra D B]

private def phaseOneSupport_qsup_Ht : Submonoid S where
  carrier := {x | (x : Laurent R r).IsHomogeneous ∧ x ∉ n}
  one_mem' := ⟨⟨0, by rw [Subalgebra.coe_one]; exact phaseOneSupport_qsup_homog_one⟩,
    (Ideal.ne_top_iff_one n).1 Ideal.IsPrime.ne_top'⟩
  mul_mem' := by
    rintro x y ⟨⟨a, ha⟩, hx⟩ ⟨⟨b, hb⟩, hy⟩
    refine ⟨⟨a + b, ?_⟩, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hx hy⟩
    rw [Subalgebra.coe_mul]
    exact isHomogeneousOfDegree_mul ha hb

private theorem phaseOneSupport_qsup_one_notMem : (1 : S) ∉ n :=
  (Ideal.ne_top_iff_one n).1 Ideal.IsPrime.ne_top'

private def phaseOneSupport_qsup_HB (b : B) (l : Fin r → ℤ) : Prop :=
  ∃ (x t : S) (a c : Fin r → ℤ), (x : Laurent R r).IsHomogeneousOfDegree a ∧
    (t : Laurent R r).IsHomogeneousOfDegree c ∧ t ∉ n ∧ a - c = l ∧
    b * algebraMap D B (π t) = algebraMap D B (π x)

private theorem phaseOneSupport_qsup_HB_alg {x : S} {a : Fin r → ℤ}
    (hx : (x : Laurent R r).IsHomogeneousOfDegree a) :
    phaseOneSupport_qsup_HB n π (algebraMap D B (π x)) a :=
  ⟨x, 1, a, 0, hx, by rw [Subalgebra.coe_one]; exact phaseOneSupport_qsup_homog_one,
    phaseOneSupport_qsup_one_notMem n, sub_zero a, by rw [map_one, map_one, mul_one]⟩

private theorem phaseOneSupport_qsup_HB_zero (l : Fin r → ℤ) :
    phaseOneSupport_qsup_HB n π (0 : B) l := by
  have := phaseOneSupport_qsup_HB_alg n π (B := B) (x := 0) (a := l)
    (by rw [ZeroMemClass.coe_zero]; exact phaseOneSupport_qsup_homog_zero l)
  rwa [map_zero, map_zero] at this

private theorem phaseOneSupport_qsup_HB_one : phaseOneSupport_qsup_HB n π (1 : B) 0 := by
  have := phaseOneSupport_qsup_HB_alg n π (B := B) (x := 1) (a := 0)
    (by rw [Subalgebra.coe_one]; exact phaseOneSupport_qsup_homog_one)
  rwa [map_one, map_one] at this

private theorem phaseOneSupport_qsup_HB_mul {b b' : B} {l l' : Fin r → ℤ}
    (h : phaseOneSupport_qsup_HB n π b l) (h' : phaseOneSupport_qsup_HB n π b' l') :
    phaseOneSupport_qsup_HB n π (b * b') (l + l') := by
  obtain ⟨x, t, a, c, hx, ht, htn, hl, he⟩ := h
  obtain ⟨x', t', a', c', hx', ht', htn', hl', he'⟩ := h'
  refine ⟨x * x', t * t', a + a', c + c', ?_, ?_,
    fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim htn htn', ?_, ?_⟩
  · rw [Subalgebra.coe_mul]; exact isHomogeneousOfDegree_mul hx hx'
  · rw [Subalgebra.coe_mul]; exact isHomogeneousOfDegree_mul ht ht'
  · rw [← hl, ← hl']; abel
  · simp only [map_mul]
    linear_combination (b' * algebraMap D B (π t')) * he + algebraMap D B (π x) * he'

private theorem phaseOneSupport_qsup_HB_add {b b' : B} {l : Fin r → ℤ}
    (h : phaseOneSupport_qsup_HB n π b l) (h' : phaseOneSupport_qsup_HB n π b' l) :
    phaseOneSupport_qsup_HB n π (b + b') l := by
  obtain ⟨x, t, a, c, hx, ht, htn, hl, he⟩ := h
  obtain ⟨x', t', a', c', hx', ht', htn', hl', he'⟩ := h'
  refine ⟨x * t' + x' * t, t * t', a + c', c + c', ?_, ?_,
    fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim htn htn', by rw [← hl]; abel, ?_⟩
  · rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul]
    refine phaseOneSupport_qsup_homog_add (isHomogeneousOfDegree_mul hx ht') ?_
    have e : a - c = a' - c' := hl.trans hl'.symm
    have : a + c' = a' + c := by
      calc a + c' = (a - c) + (c + c') := by abel
        _ = (a' - c') + (c + c') := by rw [e]
        _ = a' + c := by abel
    rw [this]
    exact isHomogeneousOfDegree_mul hx' ht
  · rw [Subalgebra.coe_mul]; exact isHomogeneousOfDegree_mul ht ht'
  · simp only [map_mul, map_add]
    linear_combination algebraMap D B (π t') * he + algebraMap D B (π t) * he'

private theorem phaseOneSupport_qsup_HB_neg {b : B} {l : Fin r → ℤ}
    (h : phaseOneSupport_qsup_HB n π b l) : phaseOneSupport_qsup_HB n π (-b) l := by
  obtain ⟨x, t, a, c, hx, ht, htn, hl, he⟩ := h
  refine ⟨-x, t, a, c, ?_, ht, htn, hl, ?_⟩
  · rw [NegMemClass.coe_neg]; exact phaseOneSupport_qsup_homog_neg hx
  · simp only [map_neg]
    linear_combination (-1 : B) * he

private theorem phaseOneSupport_qsup_HB_pow {b : B} {l : Fin r → ℤ}
    (h : phaseOneSupport_qsup_HB n π b l) (m : ℕ) :
    phaseOneSupport_qsup_HB n π (b ^ m) (m • l) := by
  induction m with
  | zero => rw [pow_zero, zero_smul]; exact phaseOneSupport_qsup_HB_one n π
  | succ m ih => rw [pow_succ, succ_nsmul]; exact phaseOneSupport_qsup_HB_mul n π ih h

private theorem phaseOneSupport_qsup_HB_prod {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (g : ι → B) (d : ι → (Fin r → ℤ)) (h : ∀ i ∈ F, phaseOneSupport_qsup_HB n π (g i) (d i)) :
    phaseOneSupport_qsup_HB n π (∏ i ∈ F, g i) (∑ i ∈ F, d i) := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact phaseOneSupport_qsup_HB_one n π
  | insert j F hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact phaseOneSupport_qsup_HB_mul n π (h j (Finset.mem_insert_self j F))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [IsDomain D] [IsLocalization ((phaseOneSupport_qsup_Ht n).map π) B]

private theorem phaseOneSupport_qsup_isUnit {t : S} {c : Fin r → ℤ}
    (ht : (t : Laurent R r).IsHomogeneousOfDegree c) (htn : t ∉ n) :
    IsUnit (algebraMap D B (π t)) :=
  IsLocalization.map_units B
    (⟨π t, t, ⟨⟨c, ht⟩, htn⟩, rfl⟩ : (phaseOneSupport_qsup_Ht n).map π)

variable (hπ : ∀ x, π x = 0 ↔ x ∈ n)
include hπ

private theorem phaseOneSupport_qsup_injective : Function.Injective (algebraMap D B) := by
  refine IsLocalization.injective B (M := (phaseOneSupport_qsup_Ht n).map π) ?_
  rintro _ ⟨t, ⟨_, htn⟩, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rwa [Ne, hπ]

private theorem phaseOneSupport_qsup_nontrivial : Nontrivial B :=
  (phaseOneSupport_qsup_injective n π (B := B) hπ).nontrivial

private theorem phaseOneSupport_qsup_eq_zero_of_mem {b : B} {x t : S}
    {c : Fin r → ℤ} (ht : (t : Laurent R r).IsHomogeneousOfDegree c) (htn : t ∉ n) (hxn : x ∈ n)
    (he : b * algebraMap D B (π t) = algebraMap D B (π x)) : b = 0 := by
  rw [(hπ x).2 hxn, map_zero] at he
  exact (IsUnit.mul_left_eq_zero (phaseOneSupport_qsup_isUnit n π ht htn)).1 he

private theorem phaseOneSupport_qsup_HB_inv {b : B} {l : Fin r → ℤ}
    (h : phaseOneSupport_qsup_HB n π b l) (hb : b ≠ 0) :
    ∃ c, b * c = 1 ∧ phaseOneSupport_qsup_HB n π c (-l) := by
  obtain ⟨x, t, a, c, hx, ht, htn, hl, he⟩ := h
  have hxn : x ∉ n := fun hxn => hb (phaseOneSupport_qsup_eq_zero_of_mem n π hπ ht htn hxn he)
  obtain ⟨X, hX⟩ := phaseOneSupport_qsup_isUnit n π (B := B) hx hxn
  refine ⟨algebraMap D B (π t) * ↑X⁻¹, ?_, t, x, c, a, ht, hx, hxn, by rw [← hl]; abel, ?_⟩
  · rw [← mul_assoc, he, ← hX, Units.mul_inv]
  · rw [← hX, mul_assoc, Units.inv_mul, mul_one]

private theorem phaseOneSupport_qsup_HB_mem {b : B} {l : Fin r → ℤ}
    (h : phaseOneSupport_qsup_HB n π b l) (hb : b ≠ 0) : l ∈ degreeGroup n := by
  obtain ⟨x, t, a, c, hx, ht, htn, hl, he⟩ := h
  have hxn : x ∉ n := fun hxn => hb (phaseOneSupport_qsup_eq_zero_of_mem n π hπ ht htn hxn he)
  rw [← hl]
  exact sub_mem (AddSubgroup.subset_closure ⟨x, hx, hxn⟩) (AddSubgroup.subset_closure ⟨t, ht, htn⟩)

private theorem phaseOneSupport_qsup_HB_unit_inv (u : Bˣ) {l : Fin r → ℤ}
    (h : phaseOneSupport_qsup_HB n π (u : B) l) :
    phaseOneSupport_qsup_HB n π ((u⁻¹ : Bˣ) : B) (-l) := by
  have := phaseOneSupport_qsup_nontrivial n π (B := B) hπ
  obtain ⟨c, hc, hc'⟩ := phaseOneSupport_qsup_HB_inv n π hπ h u.ne_zero
  rwa [Units.inv_eq_of_mul_eq_one_right hc]

private theorem phaseOneSupport_qsup_HB_zpow (u : Bˣ) {l : Fin r → ℤ}
    (h : phaseOneSupport_qsup_HB n π (u : B) l) (z : ℤ) :
    phaseOneSupport_qsup_HB n π ((u ^ z : Bˣ) : B) (z • l) := by
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, natCast_zsmul]
    exact phaseOneSupport_qsup_HB_pow n π h m
  | negSucc m =>
    rw [zpow_negSucc, negSucc_zsmul]
    refine phaseOneSupport_qsup_HB_unit_inv n π hπ _ ?_
    rw [Units.val_pow_eq_pow_val]
    exact phaseOneSupport_qsup_HB_pow n π h (m + 1)

private theorem phaseOneSupport_qsup_exists_unit {l : Fin r → ℤ} (hl : l ∈ degreeGroup n) :
    ∃ u : Bˣ, phaseOneSupport_qsup_HB n π (u : B) l := by
  induction hl using AddSubgroup.closure_induction with
  | mem l hl =>
    obtain ⟨x, hx, hxn⟩ := hl
    exact ⟨(phaseOneSupport_qsup_isUnit n π (B := B) hx hxn).unit, by
      rw [IsUnit.unit_spec]; exact phaseOneSupport_qsup_HB_alg n π hx⟩
  | zero => exact ⟨1, by rw [Units.val_one]; exact phaseOneSupport_qsup_HB_one n π⟩
  | add l l' _ _ ih ih' =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := ih'
    exact ⟨u * v, by rw [Units.val_mul]; exact phaseOneSupport_qsup_HB_mul n π hu hv⟩
  | neg l _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨u⁻¹, phaseOneSupport_qsup_HB_unit_inv n π hπ u hu⟩

omit hπ in
private theorem phaseOneSupport_qsup_induction (hS : IsGradedSubalgebra S)
    {Q : B → Prop} (h0 : Q 0) (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hhom : ∀ b l, phaseOneSupport_qsup_HB n π b l → Q b) (hsurj : Function.Surjective π)
    (b : B) : Q b := by
  obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective ((phaseOneSupport_qsup_Ht n).map π) b
  obtain ⟨t, ⟨⟨c, ht⟩, htn⟩, hts⟩ := s.2
  obtain ⟨x, rfl⟩ := hsurj d
  dsimp only
  rw [IsLocalization.mk'_eq_mul_mk'_one, phaseOneSupport_qsup_eq_sum_component hS x, map_sum, map_sum,
    Finset.sum_mul]
  refine Finset.sum_induction _ Q hadd h0 fun m _ => hhom _ (m - c)
    ⟨⟨Laurent.component (x : Laurent R r) m, hS x x.2 m⟩, t, m, c,
      phaseOneSupport_qsup_component_isHomogeneous _ _, ht, htn, rfl, ?_⟩
  rw [mul_assoc, hts, IsLocalization.mk'_spec, map_one, mul_one]

omit hπ in
private theorem phaseOneSupport_qsup_common {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (f : ι → B) (d : ι → (Fin r → ℤ))
    (hf : ∀ i ∈ F, phaseOneSupport_qsup_HB n π (f i) (d i)) :
    ∃ (t : S) (c : Fin r → ℤ) (x : ι → S), (t : Laurent R r).IsHomogeneousOfDegree c ∧ t ∉ n ∧
      ∀ i ∈ F, (x i : Laurent R r).IsHomogeneousOfDegree (d i + c) ∧
        f i * algebraMap D B (π t) = algebraMap D B (π (x i)) := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨1, 0, fun _ => 0, by rw [Subalgebra.coe_one]; exact phaseOneSupport_qsup_homog_one,
      phaseOneSupport_qsup_one_notMem n, by simp⟩
  | insert j F hj ih =>
    obtain ⟨t, c, x, ht, htn, hx⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    obtain ⟨xj, tj, aj, cj, hxj, htj, htjn, hlj, hej⟩ := hf j (Finset.mem_insert_self j F)
    refine ⟨t * tj, c + cj, fun i => if i = j then xj * t else x i * tj, ?_,
      fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim htn htjn, ?_⟩
    · rw [Subalgebra.coe_mul]; exact isHomogeneousOfDegree_mul ht htj
    · intro i hi
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        refine ⟨?_, ?_⟩
        · rw [Subalgebra.coe_mul]
          have : d i + (c + cj) = aj + c := by rw [← hlj]; abel
          rw [this]
          exact isHomogeneousOfDegree_mul hxj ht
        · simp only [map_mul]
          linear_combination algebraMap D B (π t) * hej
      · simp only [if_neg hij]
        obtain ⟨hxi, hei⟩ := hx i (Finset.mem_of_mem_insert_of_ne hi hij)
        refine ⟨?_, ?_⟩
        · rw [Subalgebra.coe_mul, ← add_assoc]
          exact isHomogeneousOfDegree_mul hxi htj
        · simp only [map_mul]
          linear_combination algebraMap D B (π tj) * hei

private theorem phaseOneSupport_qsup_sum_eq_zero (hn : IsHomogeneousIdealOf n) {ι : Type*}
    [DecidableEq ι] (F : Finset ι) (f : ι → B) (d : ι → (Fin r → ℤ))
    (hd : Set.InjOn d F) (hf : ∀ i ∈ F, phaseOneSupport_qsup_HB n π (f i) (d i))
    (hsum : ∑ i ∈ F, f i = 0) : ∀ i ∈ F, f i = 0 := by
  obtain ⟨t, c, x, ht, htn, hx⟩ := phaseOneSupport_qsup_common n π F f d hf
  have hxs : (∑ i ∈ F, x i) ∈ n := by
    rw [← hπ]
    apply phaseOneSupport_qsup_injective n π (B := B) hπ
    rw [map_sum, map_sum, map_zero, ← Finset.sum_congr rfl (fun i hi => (hx i hi).2),
      ← Finset.sum_mul, hsum, zero_mul]
  intro j hj
  have hcoeff : ((∑ i ∈ F, x i : S) : Laurent R r).coeff (d j + c) =
      (x j : Laurent R r).coeff (d j + c) := by
    rw [AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j]
    · intro i hi hij
      exact (hx i hi).1 (d j + c) (fun h => hij (hd hi hj (add_right_cancel h).symm))
    · intro h
      exact absurd hj h
  have hcomp : Laurent.component ((∑ i ∈ F, x i : S) : Laurent R r) (d j + c) =
      (x j : Laurent R r) := by
    rw [Laurent.component, hcoeff, ← eq_monomial_of_isHomogeneousOfDegree (hx j hj).1]
  have hxj : x j ∈ n := by
    have := hn _ hxs (d j + c) (by rw [hcomp]; exact (x j).2)
    convert this using 1
    exact Subtype.ext hcomp.symm
  exact phaseOneSupport_qsup_eq_zero_of_mem n π hπ ht htn hxj (hx j hj).2

end Graded

section Field

variable (n : Ideal S) [n.IsPrime] {D : Type*} [CommRing D] [IsDomain D] (π : S →+* D)
  {B : Type*} [CommRing B] [Algebra D B] [IsLocalization ((phaseOneSupport_qsup_Ht n).map π) B]

private def phaseOneSupport_qsup_K : Subring B where
  carrier := {b | phaseOneSupport_qsup_HB n π b 0}
  zero_mem' := phaseOneSupport_qsup_HB_zero n π 0
  one_mem' := phaseOneSupport_qsup_HB_one n π
  add_mem' := fun ha hb => phaseOneSupport_qsup_HB_add n π ha hb
  neg_mem' := fun ha => phaseOneSupport_qsup_HB_neg n π ha
  mul_mem' := fun ha hb => by
    have := phaseOneSupport_qsup_HB_mul n π ha hb
    rwa [add_zero] at this

private theorem phaseOneSupport_qsup_mem_K {b : B} :
    b ∈ phaseOneSupport_qsup_K n π ↔ phaseOneSupport_qsup_HB n π b 0 :=
  Iff.rfl

private theorem phaseOneSupport_qsup_K_isField (hπ : ∀ x, π x = 0 ↔ x ∈ n) :
    IsField (phaseOneSupport_qsup_K n π (B := B)) where
  exists_pair_ne := by
    have := phaseOneSupport_qsup_nontrivial n π (B := B) hπ
    exact ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm := fun a b => mul_comm a b
  mul_inv_cancel := by
    intro a ha
    obtain ⟨c, hc, hc'⟩ := phaseOneSupport_qsup_HB_inv n π hπ a.2 (fun h => ha (Subtype.ext h))
    rw [neg_zero] at hc'
    exact ⟨⟨c, hc'⟩, Subtype.ext hc⟩

private theorem phaseOneSupport_qsup_regular (hS : IsGradedSubalgebra S)
    (hn : IsHomogeneousIdealOf n) (hπ : ∀ x, π x = 0 ↔ x ∈ n) (hsurj : Function.Surjective π)
    (P : Ideal B) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  classical
  let _ : Field (phaseOneSupport_qsup_K n π (B := B)) :=
    (phaseOneSupport_qsup_K_isField n π hπ).toField
  obtain ⟨k, bG⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r))
    (AddSubgroup.toIntSubmodule (degreeGroup n))
  set v : Fin k → (Fin r → ℤ) := fun i => ((bG i : AddSubgroup.toIntSubmodule (degreeGroup n)) :
    Fin r → ℤ) with hv
  have hvG : ∀ i, v i ∈ degreeGroup n := fun i => (bG i).2
  have hvli : LinearIndependent ℤ v :=
    bG.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  choose u hu using fun i => phaseOneSupport_qsup_exists_unit n π (B := B) hπ (hvG i)
  set Ψ : MvPolynomial (Fin k) (phaseOneSupport_qsup_K n π (B := B)) →+* B :=
    MvPolynomial.eval₂Hom (phaseOneSupport_qsup_K n π).subtype (fun i => (u i : B)) with hΨ
  have hΨmono : ∀ (a : Fin k →₀ ℕ) (c : phaseOneSupport_qsup_K n π (B := B)),
      Ψ (MvPolynomial.monomial a c) = (c : B) * ∏ i, (u i : B) ^ (a i) := by
    intro a c
    rw [hΨ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have hunit : ∀ a : Fin k →₀ ℕ, IsUnit (∏ i, (u i : B) ^ (a i)) := by
    intro a
    have : ∏ i, (u i : B) ^ (a i) = ((∏ i, u i ^ (a i) : Bˣ) : B) := by
      rw [Units.coe_prod]
      simp only [Units.val_pow_eq_pow_val]
    rw [this]
    exact Units.isUnit _
  let d : (Fin k →₀ ℕ) → (Fin r → ℤ) := fun a => ∑ i, a i • v i
  have hdeg : ∀ (a : Fin k →₀ ℕ) (c : phaseOneSupport_qsup_K n π (B := B)),
      phaseOneSupport_qsup_HB n π (Ψ (MvPolynomial.monomial a c)) (d a) := by
    intro a c
    rw [hΨmono, ← zero_add (d a)]
    exact phaseOneSupport_qsup_HB_mul n π c.2 (phaseOneSupport_qsup_HB_prod n π _ _ _
      fun i _ => phaseOneSupport_qsup_HB_pow n π (hu i) (a i))
  have hdinj : Function.Injective d := by
    intro a a' h
    have h' : ∑ i, ((a i : ℤ) - a' i) • v i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
      exact sub_eq_zero.2 h
    have := Fintype.linearIndependent_iff.1 hvli _ h'
    ext i
    have := this i
    omega
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    conv_lhs at hf => rw [MvPolynomial.as_sum f]
    rw [map_sum] at hf
    have h0 := phaseOneSupport_qsup_sum_eq_zero n π hπ hn f.support
      (fun a => Ψ (MvPolynomial.monomial a (MvPolynomial.coeff a f))) d hdinj.injOn
      (fun a _ => hdeg a _) hf
    refine MvPolynomial.ext _ _ fun a => ?_
    rw [MvPolynomial.coeff_zero_apply]
    by_contra hne
    have := h0 a (MvPolynomial.mem_support_iff.2 hne)
    rw [hΨmono, IsUnit.mul_left_eq_zero (hunit a)] at this
    exact hne (Subtype.ext this)
  set X0 : MvPolynomial (Fin k) (phaseOneSupport_qsup_K n π (B := B)) :=
    ∏ i, MvPolynomial.X i with hX0
  have hΨX0 : Ψ X0 = ∏ i, (u i : B) := by
    rw [hX0, map_prod]
    exact Finset.prod_congr rfl fun i _ => MvPolynomial.eval₂Hom_X' _ _ _
  have hX0unit : IsUnit (Ψ X0) := by
    rw [hΨX0, ← Units.coe_prod]
    exact Units.isUnit _
  have key : ∀ z : B, ∃ (N : ℕ) (p : MvPolynomial (Fin k) (phaseOneSupport_qsup_K n π (B := B))),
      z * Ψ X0 ^ N = Ψ p := by
    refine phaseOneSupport_qsup_induction n π hS ⟨0, 0, by rw [zero_mul, map_zero]⟩ ?_ ?_ hsurj
    · rintro a b ⟨N₁, p₁, h₁⟩ ⟨N₂, p₂, h₂⟩
      refine ⟨N₁ + N₂, p₁ * X0 ^ N₂ + p₂ * X0 ^ N₁, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add, ← h₁, ← h₂]
      ring
    · intro b l hb
      by_cases hb0 : b = 0
      · exact ⟨0, 0, by rw [hb0, zero_mul, map_zero]⟩
      have hl := phaseOneSupport_qsup_HB_mem n π hπ hb hb0
      set w := bG.repr ⟨l, hl⟩ with hw
      have hlw : ∑ i, w i • v i = l := by
        have := congrArg Subtype.val (bG.sum_repr ⟨l, hl⟩)
        rw [Submodule.coe_sum] at this
        simp only [Submodule.coe_smul] at this
        exact this
      set U : Bˣ := ∏ i, u i ^ (w i) with hU
      have hUdeg : phaseOneSupport_qsup_HB n π (U : B) l := by
        rw [hU, Units.coe_prod, ← hlw]
        exact phaseOneSupport_qsup_HB_prod n π _ _ _ fun i _ =>
          phaseOneSupport_qsup_HB_zpow n π hπ (u i) (hu i) (w i)
      have hκ : b * ((U⁻¹ : Bˣ) : B) ∈ phaseOneSupport_qsup_K n π := by
        rw [phaseOneSupport_qsup_mem_K, ← add_neg_cancel l]
        exact phaseOneSupport_qsup_HB_mul n π hb (phaseOneSupport_qsup_HB_unit_inv n π hπ U hUdeg)
      set N : ℕ := ∑ i, (-(w i)).toNat with hN
      have hpos : ∀ i, 0 ≤ w i + (N : ℤ) := by
        intro i
        have h1 : -(w i) ≤ ((-(w i)).toNat : ℤ) := Int.self_le_toNat _
        have h2 : (-(w i)).toNat ≤ N :=
          Finset.single_le_sum (f := fun j => (-(w j)).toNat) (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        have h3 : ((-(w i)).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast h2
        linarith
      refine ⟨N, MvPolynomial.C ⟨_, hκ⟩ * ∏ i, MvPolynomial.X i ^ (w i + (N : ℤ)).toNat, ?_⟩
      have hunits : U⁻¹ * ∏ i, u i ^ (w i + (N : ℤ)) = (∏ i, u i) ^ N := by
        simp only [zpow_add, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_pow, hU,
          inv_mul_cancel_left]
      have hcoe : ∀ i, ((u i ^ (w i + (N : ℤ)) : Bˣ) : B) = (u i : B) ^ (w i + (N : ℤ)).toNat := by
        intro i
        conv_lhs => rw [← Int.toNat_of_nonneg (hpos i)]
        rw [zpow_natCast, Units.val_pow_eq_pow_val]
      rw [hΨX0, map_mul, map_prod, ← Units.coe_prod, ← Units.val_pow_eq_pow_val, ← hunits,
        Units.val_mul, Units.coe_prod]
      simp only [hcoe, map_pow, hΨ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Subring.coe_subtype]
      ring
  let _ : Algebra (MvPolynomial (Fin k) (phaseOneSupport_qsup_K n π (B := B))) B := Ψ.toAlgebra
  have hloc : IsLocalization (Submonoid.powers X0) B := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, m, rfl⟩
      change IsUnit (Ψ (X0 ^ m))
      rw [map_pow]
      exact hX0unit.pow m
    · intro z
      obtain ⟨N, p, hp⟩ := key z
      exact ⟨(p, ⟨X0 ^ N, N, rfl⟩), by change z * Ψ (X0 ^ N) = Ψ p; rwa [map_pow]⟩
    · intro x y hxy
      exact ⟨1, by rw [hinj hxy]⟩
  have hQ := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers X0) (Localization.AtPrime P) P
  have hreg := IsRegularRing.isRegularLocalRing_localization
    (P.comap (algebraMap (MvPolynomial (Fin k) (phaseOneSupport_qsup_K n π (B := B))) B))
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (P.comap (algebraMap (MvPolynomial (Fin k) (phaseOneSupport_qsup_K n π (B := B))) B)).primeCompl
    (Localization.AtPrime
      (P.comap (algebraMap (MvPolynomial (Fin k) (phaseOneSupport_qsup_K n π (B := B))) B)))
    (Localization.AtPrime P)).toRingEquiv

end Field

section Generators

open IsLocalRing

private theorem phaseOneSupport_qsup_gens (hS : IsGradedSubalgebra S) [IsNoetherianRing S]
    (n : Ideal S) [n.IsPrime] (hn : IsHomogeneousIdealOf n) :
    ∃ (e : ℕ) (t : Fin e → S) (dt : Fin e → (Fin r → ℤ)),
      e = (maximalIdeal (Localization.AtPrime n)).spanFinrank ∧
      (∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (dt i)) ∧ (∀ i, t i ∈ n) ∧
      Ideal.span (Set.range fun i => algebraMap S (Localization.AtPrime n) (t i)) =
        maximalIdeal (Localization.AtPrime n) := by
  classical
  have : IsNoetherianRing (Localization.AtPrime n) :=
    IsLocalization.isNoetherianRing n.primeCompl _ inferInstance
  let s0 : Set (maximalIdeal (Localization.AtPrime n)) :=
    {z | ∃ h : S, h ∈ n ∧ (h : Laurent R r).IsHomogeneous ∧
      algebraMap S (Localization.AtPrime n) h = z}
  have hs0 : Submodule.span (Localization.AtPrime n) s0 = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype _)
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    refine Eq.trans ?_ (span_homogeneous_eq_maximalIdeal hS n hn)
    congr 1
    ext a
    constructor
    · rintro ⟨z, ⟨h, hh, hhom, hz⟩, rfl⟩
      exact ⟨h, hh, hhom, hz⟩
    · rintro ⟨h, hh, hhom, rfl⟩
      exact ⟨⟨_, (IsLocalization.AtPrime.to_map_mem_maximal_iff _ n h).2 hh⟩, ⟨h, hh, hhom, rfl⟩,
        rfl⟩
  have hspan := (CotangentSpace.span_image_eq_top_iff (R := Localization.AtPrime n)).2 hs0
  rw [Set.image_eq_range] at hspan
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' (ResidueField (Localization.AtPrime n))
    (fun z : s0 => (maximalIdeal (Localization.AtPrime n)).toCotangent z)
  rw [hspan] at hsp
  let bas := Module.Basis.mk hli (by rw [hsp])
  have : Finite κ := Module.Finite.finite_basis bas
  let _ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = (maximalIdeal (Localization.AtPrime n)).spanFinrank := by
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, Module.finrank_eq_card_basis bas]
  let eq := Fintype.equivFin κ
  choose t ht using fun j : κ => (a j).2
  refine ⟨Fintype.card κ, fun i => t (eq.symm i), fun i => (ht (eq.symm i)).2.1.choose, hcard,
    fun i => (ht (eq.symm i)).2.1.choose_spec, fun i => (ht (eq.symm i)).1, ?_⟩
  have hs1 : Submodule.span (Localization.AtPrime n)
      (Set.range fun j => ((a j : maximalIdeal (Localization.AtPrime n)))) = ⊤ := by
    rw [← CotangentSpace.span_image_eq_top_iff, ← Set.range_comp]
    exact hsp
  have := congrArg (Submodule.map (maximalIdeal (Localization.AtPrime n)).subtype) hs1
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
  rw [← this]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨eq.symm i, (ht (eq.symm i)).2.2.symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨eq j, ?_⟩
    simp only [Equiv.symm_apply_apply, Function.comp_apply]
    exact (ht j).2.2

private theorem phaseOneSupport_qsup_core_le (hS : IsGradedSubalgebra S) [IsNoetherianRing S]
    (y : Ideal S) [y.IsPrime] [(homogeneousCore y).IsPrime] {e : ℕ} (t : Fin e → S)
    (dt : Fin e → (Fin r → ℤ)) (ht : ∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (dt i))
    (htn : ∀ i, t i ∈ homogeneousCore y)
    (hspan : Ideal.span (Set.range fun i =>
        algebraMap S (Localization.AtPrime (homogeneousCore y)) (t i)) =
      maximalIdeal (Localization.AtPrime (homogeneousCore y))) :
    Ideal.map (algebraMap S (Localization.AtPrime y)) (homogeneousCore y) ≤
      Ideal.span (Set.range fun i => algebraMap S (Localization.AtPrime y) (t i)) := by
  have hn := (homogeneousCore_isPrime hS y).2.1
  rw [Ideal.map_le_iff_le_comap]
  refine Ideal.span_le.2 ?_
  rintro x ⟨hxy, l, hxl⟩
  have hxn : x ∈ homogeneousCore y := Ideal.subset_span ⟨hxy, l, hxl⟩
  obtain ⟨s, m, g, hs, hsn, -, hsx⟩ :=
    exists_homogeneous_expression hS _ hn t dt ht htn hspan x l hxl hxn
  have hsy : s ∉ y := fun h => hsn (Ideal.subset_span ⟨h, m, hs⟩)
  have hu : IsUnit (algebraMap S (Localization.AtPrime y) s) :=
    IsLocalization.map_units _ (⟨s, hsy⟩ : y.primeCompl)
  rw [SetLike.mem_coe, Ideal.mem_comap]
  rw [← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul, hsx, RingHom.map_finsetSum]
  exact Ideal.sum_mem _ fun i _ => by
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end Generators

section Assembly

open IsLocalRing

private theorem phaseOneSupport_qsup_height_series {α : Type*} [Preorder α] (p : LTSeries α) :
    Order.height (p 0) + p.length ≤ Order.height p.last := by
  have key : ∀ i : Fin (p.length + 1), Order.height (p 0) + (i : ℕ) ≤ Order.height (p i) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      calc Order.height (p 0) + ((i.succ : Fin _) : ℕ)
            = (Order.height (p 0) + ((i.castSucc : Fin _) : ℕ)) + 1 := by
              simp [Fin.val_succ, add_assoc]
        _ ≤ Order.height (p i.castSucc) + 1 := by gcongr
        _ ≤ Order.height (p i.succ) := Order.height_add_one_le (p.step i)
  simpa [RelSeries.last] using key (Fin.last p.length)

private theorem phaseOneSupport_qsup_height_add [IsNoetherianRing S] (n y : Ideal S) [n.IsPrime]
    [y.IsPrime] (hny : n ≤ y) [(y.map (Ideal.Quotient.mk n)).IsPrime] :
    n.height + (y.map (Ideal.Quotient.mk n)).height ≤ y.height := by
  obtain ⟨l, hlast, hlen⟩ := Ideal.exists_ltSeries_length_eq_height (y.map (Ideal.Quotient.mk n))
  let f : PrimeSpectrum (S ⧸ n) → PrimeSpectrum S :=
    fun p => ⟨p.asIdeal.comap (Ideal.Quotient.mk n), inferInstance⟩
  have hf : StrictMono f := by
    intro p q hpq
    refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun h => hpq.ne ?_
    ext1
    have := congrArg (fun I => I.map (Ideal.Quotient.mk n)) (congrArg PrimeSpectrum.asIdeal h)
    simpa only [f, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] using this
  have hcomap : (y.map (Ideal.Quotient.mk n)).comap (Ideal.Quotient.mk n) = y := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hny]
  let l' := l.map f hf
  have h1 := phaseOneSupport_qsup_height_series l'
  have h0 : n.height ≤ Order.height (l' 0) := by
    rw [show n.height = Order.height (⟨n, inferInstance⟩ : PrimeSpectrum S) from
      PrimeSpectrum.height_eq_orderHeight ⟨n, inferInstance⟩]
    refine Order.height_mono ?_
    intro x hx
    change Ideal.Quotient.mk n x ∈ (l 0).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact zero_mem _
  have hl : Order.height l'.last = y.height := by
    rw [show l'.last = f l.last from rfl, hlast]
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact congrArg Ideal.height hcomap
  calc n.height + (y.map (Ideal.Quotient.mk n)).height = n.height + (l'.length : ℕ∞) := by
        rw [← hlen]; rfl
    _ ≤ Order.height (l' 0) + l'.length := by gcongr
    _ ≤ Order.height l'.last := h1
    _ = y.height := hl

end Assembly

section Final

open IsLocalRing

private theorem phaseOneSupport_qsup_quot_regular (hS : IsGradedSubalgebra S) (n : Ideal S)
    [n.IsPrime] (hn : IsHomogeneousIdealOf n) (Y : Ideal (S ⧸ n)) [Y.IsPrime]
    (hY : ∀ x : S, (x : Laurent R r).IsHomogeneous → x ∉ n → Ideal.Quotient.mk n x ∉ Y) :
    IsRegularLocalRing (Localization.AtPrime Y) := by
  have hdisj : Disjoint (((phaseOneSupport_qsup_Ht n).map (Ideal.Quotient.mk n) :
      Submonoid (S ⧸ n)) : Set (S ⧸ n)) (Y : Set (S ⧸ n)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ⟨ht, htn⟩, rfl⟩ hY'
    exact hY t ht htn hY'
  let P := Y.map (algebraMap (S ⧸ n)
    (Localization ((phaseOneSupport_qsup_Ht n).map (Ideal.Quotient.mk n))))
  have hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ Y ‹_› hdisj
  have hreg := phaseOneSupport_qsup_regular n (Ideal.Quotient.mk n) hS hn
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) Ideal.Quotient.mk_surjective P
  have hcomap : P.comap (algebraMap (S ⧸ n) _) = Y :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ ‹_› hdisj
  have inst := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    ((phaseOneSupport_qsup_Ht n).map (Ideal.Quotient.mk n)) (Localization.AtPrime P) P
  have e : (P.comap (algebraMap (S ⧸ n)
      (Localization ((phaseOneSupport_qsup_Ht n).map (Ideal.Quotient.mk n))))).primeCompl =
        Y.primeCompl :=
    Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  have inst' : IsLocalization Y.primeCompl (Localization.AtPrime P) := by
    rw [← e]
    exact inst
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv Y.primeCompl
    (Localization.AtPrime P) (Localization.AtPrime Y)).toRingEquiv

end Final

end PhaseOneSupportQsup

set_option maxHeartbeats 850000 in
theorem phaseOneSupport_isRegularLocalRing {R : Type*} [CommRing R] {r : ℕ}
    {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S) [IsNoetherianRing S]
    (y : Ideal S) [y.IsPrime] [(homogeneousCore y).IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (homogeneousCore y))) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  classical
  have hn : IsHomogeneousIdealOf (homogeneousCore y) := (homogeneousCore_isPrime hS y).2.1
  have hny : homogeneousCore y ≤ y := homogeneousCore_le y
  have hhom : ∀ x : S, (x : Laurent R r).IsHomogeneous → x ∈ y → x ∈ homogeneousCore y :=
    fun x hx hxy => Ideal.subset_span ⟨hxy, hx⟩
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  obtain ⟨e, t, dt, he, ht, htn, hspan⟩ := phaseOneSupport_qsup_gens hS (homogeneousCore y) hn
  have hcore := phaseOneSupport_qsup_core_le hS y t dt ht htn hspan
  let Y := y.map (Ideal.Quotient.mk (homogeneousCore y))
  have hYp : Y.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hny)
  have hYcomap : Y.comap (Ideal.Quotient.mk (homogeneousCore y)) = y := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hny]
  have hYreg := phaseOneSupport_qsup_quot_regular hS _ hn Y fun x hx hxn hxY =>
    hxn (hhom x hx (by rw [← hYcomap]; exact hxY))
  have : IsNoetherianRing (Localization.AtPrime Y) :=
    IsLocalization.isNoetherianRing Y.primeCompl _ inferInstance
  obtain ⟨F, hFcard, hFspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (Ideal.fg_of_isNoetherianRing (IsLocalRing.maximalIdeal (Localization.AtPrime Y)))
  have hlift : ∀ f ∈ F, ∃ a ∈ y, f ∈ Ideal.span {(algebraMap (S ⧸ homogeneousCore y)
      (Localization.AtPrime Y) (Ideal.Quotient.mk _ a))} := by
    intro f hf
    have hfm : f ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Y) := hFspan ▸ Submodule.subset_span hf
    obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective Y.primeCompl f
    have hd : d ∈ Y := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Y) Y d,
        ← IsLocalization.mk'_spec (Localization.AtPrime Y) d s]
      exact Ideal.mul_mem_right _ _ hfm
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hd
    refine ⟨a, ha, ?_⟩
    dsimp only
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  choose a ha hfa using hlift
  let z : F → S := fun f => a f.1 f.2
  have hDle : IsLocalRing.maximalIdeal (Localization.AtPrime Y) ≤ Ideal.span (Set.range fun f : F =>
      algebraMap (S ⧸ homogeneousCore y) (Localization.AtPrime Y) (Ideal.Quotient.mk _ (z f))) := by
    rw [← hFspan]
    refine Submodule.span_le.2 fun f hf => ?_
    refine Ideal.span_le.2 ?_ (hfa f hf)
    rintro _ rfl
    exact Ideal.subset_span ⟨⟨f, hf⟩, rfl⟩
  let φ := Localization.localRingHom y Y (Ideal.Quotient.mk (homogeneousCore y)) hYcomap.symm
  have hφalg : ∀ a : S, φ (algebraMap S (Localization.AtPrime y) a) =
      algebraMap (S ⧸ homogeneousCore y) (Localization.AtPrime Y) (Ideal.Quotient.mk _ a) :=
    fun a => Localization.localRingHom_to_map _ _ _ _ a
  have hφsurj : Function.Surjective φ := by
    intro w
    obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective Y.primeCompl w
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (s : S ⧸ homogeneousCore y)
    have hby : b ∈ y.primeCompl := by
      intro hb'
      apply s.2
      rw [← hb]
      exact Ideal.mem_map_of_mem _ hb'
    refine ⟨IsLocalization.mk' (Localization.AtPrime y) a ⟨b, hby⟩, ?_⟩
    rw [Localization.localRingHom_mk']
    congr 1
    exact Subtype.ext hb
  have hker : ∀ w, φ w = 0 → w ∈ Ideal.map (algebraMap S (Localization.AtPrime y))
      (homogeneousCore y) := by
    intro w hw
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl w
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hw
    obtain ⟨⟨m, hm⟩, hma⟩ := hw
    obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective m
    have hw'y : w' ∉ y := fun h => hm (Ideal.mem_map_of_mem _ h)
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hma
    have hu : IsUnit (algebraMap S (Localization.AtPrime y) (w' * s)) :=
      IsLocalization.map_units _ (⟨w' * s, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hw'y s.2⟩ :
        y.primeCompl)
    rw [← Ideal.unit_mul_mem_iff_mem _ hu, map_mul, mul_assoc,
      IsLocalization.mk'_spec' (Localization.AtPrime y) a s, ← map_mul]
    exact Ideal.mem_map_of_mem _ hma
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime y) ≤
      Ideal.span (Set.range (fun i => algebraMap S (Localization.AtPrime y) (t i)) ∪
        Set.range (fun f : F => algebraMap S (Localization.AtPrime y) (z f))) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap]
    have h1 : φ (algebraMap S (Localization.AtPrime y) b) ∈ Ideal.map φ
        (Ideal.span (Set.range fun f : F => algebraMap S (Localization.AtPrime y) (z f))) := by
      rw [Ideal.map_span, ← Set.range_comp]
      have : (⇑φ ∘ fun f : F => algebraMap S (Localization.AtPrime y) (z f)) = fun f : F =>
          algebraMap (S ⧸ homogeneousCore y) (Localization.AtPrime Y)
            (Ideal.Quotient.mk _ (z f)) :=
        funext fun f => hφalg (z f)
      rw [this, hφalg]
      apply hDle
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Y _).2 (Ideal.mem_map_of_mem _ hb)
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective φ hφsurj] at h1
    rw [Ideal.span_union, sup_comm]
    have hle : Ideal.comap φ ⊥ ≤
        Ideal.span (Set.range fun i => algebraMap S (Localization.AtPrime y) (t i)) := by
      intro w hw
      rw [Ideal.mem_comap, Ideal.mem_bot] at hw
      exact hcore (hker w hw)
    exact sup_le_sup_left hle _ h1
  have hXfin : (Set.range (fun i => algebraMap S (Localization.AtPrime y) (t i)) ∪
      Set.range (fun f : F => algebraMap S (Localization.AtPrime y) (z f))).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  have hXm : Ideal.span (Set.range (fun i => algebraMap S (Localization.AtPrime y) (t i)) ∪
      Set.range (fun f : F => algebraMap S (Localization.AtPrime y) (z f))) =
        IsLocalRing.maximalIdeal (Localization.AtPrime y) := by
    refine le_antisymm (Ideal.span_le.2 ?_) hmax
    rintro _ (⟨i, rfl⟩ | ⟨f, rfl⟩)
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ y _).2 (hny (htn i))
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ y _).2 (ha f.1 f.2)
  have hcount : (IsLocalRing.maximalIdeal (Localization.AtPrime y)).spanFinrank ≤ e + F.card := by
    rw [← hXm]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite hXfin).trans ?_
    refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hn_ht : (e : ℕ∞) = (homogeneousCore y).height := by
    have h := hreg.spanFinrank_maximalIdeal
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (homogeneousCore y)
      (Localization.AtPrime (homogeneousCore y)), ← he] at h
    exact_mod_cast h
  have hY_ht : (F.card : ℕ∞) = Y.height := by
    have h := hYreg.spanFinrank_maximalIdeal
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Y (Localization.AtPrime Y), ← hFcard] at h
    exact_mod_cast h
  have hchain := phaseOneSupport_qsup_height_add (homogeneousCore y) y hny
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height y (Localization.AtPrime y)]
  have hfin : ((IsLocalRing.maximalIdeal (Localization.AtPrime y)).spanFinrank : ℕ∞) ≤ y.height := by
    calc ((IsLocalRing.maximalIdeal (Localization.AtPrime y)).spanFinrank : ℕ∞)
          ≤ ((e + F.card : ℕ) : ℕ∞) := by exact_mod_cast hcount
      _ = (homogeneousCore y).height + Y.height := by rw [Nat.cast_add, hn_ht, hY_ht]
      _ ≤ y.height := hchain
  exact_mod_cast hfin

end LargeCharacteristic.Mixed

end
