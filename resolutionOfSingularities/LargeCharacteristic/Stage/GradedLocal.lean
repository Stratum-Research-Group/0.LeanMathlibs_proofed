import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Stage.Basic
import LargeCharacteristic.Stage.LocalNakayama

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

def homogeneousCore {S : Subalgebra R (Laurent R r)} (Q : Ideal S) : Ideal S :=
  Ideal.span {x | x ∈ Q ∧ (x : Laurent R r).IsHomogeneous}

theorem homogeneousCore_le {S : Subalgebra R (Laurent R r)} (Q : Ideal S) : homogeneousCore Q ≤ Q :=
  Ideal.span_le.2 fun _ hx => hx.1

theorem eq_monomial_of_isHomogeneousOfDegree {x : Laurent R r} {l : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) : x = Laurent.monomial l (x.coeff l) := by
  classical
  rw [← AddMonoidAlgebra.coeff_inj]
  ext m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h
    rfl
  · exact hx m (Ne.symm h)

theorem isHomogeneousOfDegree_mul {x y : Laurent R r} {l m : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) (hy : y.IsHomogeneousOfDegree m) :
    (x * y).IsHomogeneousOfDegree (l + m) := by
  rw [eq_monomial_of_isHomogeneousOfDegree hx, eq_monomial_of_isHomogeneousOfDegree hy,
    Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_mul_single]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

theorem degreeSet_zero_mem_add_mem {S : Subalgebra R (Laurent R r)} (Q : Ideal S) [Q.IsPrime] :
    (0 : Fin r → ℤ) ∈ degreeSet Q ∧
      ∀ l m, l ∈ degreeSet Q → m ∈ degreeSet Q → l + m ∈ degreeSet Q := by
  refine ⟨⟨1, ?_, (Ideal.ne_top_iff_one Q).1 Ideal.IsPrime.ne_top'⟩, ?_⟩
  · rw [Subalgebra.coe_one, AddMonoidAlgebra.one_def]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  · rintro l m ⟨x, hx, hxQ⟩ ⟨y, hy, hyQ⟩
    refine ⟨x * y, ?_, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hxQ hyQ⟩
    rw [Subalgebra.coe_mul]
    exact isHomogeneousOfDegree_mul hx hy

def degreeMonoid {S : Subalgebra R (Laurent R r)} (Q : Ideal S) [Q.IsPrime] :
    AddSubmonoid (Fin r → ℤ) where
  carrier := degreeSet Q
  zero_mem' := (degreeSet_zero_mem_add_mem Q).1
  add_mem' := fun {l m} hl hm => (degreeSet_zero_mem_add_mem Q).2 l m hl hm

section GradedLocalHelpers

open Laurent

private theorem gradedLocal_component_add (x y : Laurent R r) (l : Fin r → ℤ) :
    component (x + y) l = component x l + component y l := by
  simp [component, monomial, AddMonoidAlgebra.single_add]

private theorem gradedLocal_component_zero (l : Fin r → ℤ) : component (0 : Laurent R r) l = 0 := by
  simp [component, monomial]

private theorem gradedLocal_component_of_coeff_eq_zero {x : Laurent R r} {l : Fin r → ℤ}
    (h : x.coeff l = 0) : component x l = 0 := by
  simp [component, monomial, h]

private theorem gradedLocal_component_of_isHomogeneousOfDegree {x : Laurent R r} {m : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree m) (l : Fin r → ℤ) :
    component x l = if l = m then x else 0 := by
  split_ifs with h
  · subst h
    exact (eq_monomial_of_isHomogeneousOfDegree hx).symm
  · exact gradedLocal_component_of_coeff_eq_zero (hx l h)

private theorem gradedLocal_component_hom_mul {g : Laurent R r} {m : Fin r → ℤ}
    (hg : g.IsHomogeneousOfDegree m) (x : Laurent R r) (n : Fin r → ℤ) :
    component (g * x) n = g * component x (n - m) := by
  rw [eq_monomial_of_isHomogeneousOfDegree hg]
  simp only [component, monomial, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single_mul_apply, add_sub_cancel, neg_add_eq_sub]

private def gradedLocal_gc {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S) (x : S)
    (l : Fin r → ℤ) : S :=
  ⟨component (x : Laurent R r) l, hS x x.2 l⟩

private theorem gradedLocal_coe_gc {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (x : S) (l : Fin r → ℤ) : (gradedLocal_gc hS x l : Laurent R r) = component (x : Laurent R r) l :=
  rfl

private theorem gradedLocal_gc_isHomogeneousOfDegree {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) (x : S) (l : Fin r → ℤ) :
    ((gradedLocal_gc hS x l : S) : Laurent R r).IsHomogeneousOfDegree l :=
  monomial_isHomogeneousOfDegree _ _

private theorem gradedLocal_sum_gc {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (x : S) : ∑ l ∈ (x : Laurent R r).coeff.support, gradedLocal_gc hS x l = x := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [gradedLocal_coe_gc, component, monomial]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (x : Laurent R r)]
  rfl

private theorem gradedLocal_gc_add {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (x y : S) (l : Fin r → ℤ) :
    gradedLocal_gc hS (x + y) l = gradedLocal_gc hS x l + gradedLocal_gc hS y l :=
  Subtype.ext (gradedLocal_component_add _ _ _)

private theorem gradedLocal_gc_zero {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (l : Fin r → ℤ) : gradedLocal_gc hS (0 : S) l = 0 :=
  Subtype.ext (gradedLocal_component_zero _)

private theorem gradedLocal_gc_sum {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    {ι : Type*} (s : Finset ι) (f : ι → S) (l : Fin r → ℤ) :
    gradedLocal_gc hS (∑ i ∈ s, f i) l = ∑ i ∈ s, gradedLocal_gc hS (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradedLocal_gc_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gradedLocal_gc_add, ih]

private theorem gradedLocal_gc_sub {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (x y : S) (l : Fin r → ℤ) :
    gradedLocal_gc hS (x - y) l = gradedLocal_gc hS x l - gradedLocal_gc hS y l := by
  rw [eq_sub_iff_add_eq, ← gradedLocal_gc_add, sub_add_cancel]

private theorem gradedLocal_gc_of_coeff_eq_zero {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) {x : S} {l : Fin r → ℤ} (h : (x : Laurent R r).coeff l = 0) :
    gradedLocal_gc hS x l = 0 :=
  Subtype.ext (gradedLocal_component_of_coeff_eq_zero h)

private theorem gradedLocal_gc_of_isHomogeneousOfDegree {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) {x : S} {m : Fin r → ℤ}
    (hx : (x : Laurent R r).IsHomogeneousOfDegree m) (l : Fin r → ℤ) :
    gradedLocal_gc hS x l = if l = m then x else 0 := by
  apply Subtype.ext
  rw [gradedLocal_coe_gc, gradedLocal_component_of_isHomogeneousOfDegree hx]
  split_ifs <;> rfl

private theorem gradedLocal_gc_hom_mul {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    {g : S} {m : Fin r → ℤ} (hg : (g : Laurent R r).IsHomogeneousOfDegree m) (x : S)
    (n : Fin r → ℤ) : gradedLocal_gc hS (g * x) n = g * gradedLocal_gc hS x (n - m) :=
  Subtype.ext (gradedLocal_component_hom_mul hg _ _)

private theorem gradedLocal_gc_mul_hom {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    {g : S} {m : Fin r → ℤ} (hg : (g : Laurent R r).IsHomogeneousOfDegree m) (x : S)
    (n : Fin r → ℤ) : gradedLocal_gc hS (x * g) n = gradedLocal_gc hS x (n - m) * g := by
  rw [mul_comm, gradedLocal_gc_hom_mul hS hg, mul_comm]

private theorem gradedLocal_gc_sum_gc {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (x : S) (A : Finset (Fin r → ℤ)) (n : Fin r → ℤ) :
    gradedLocal_gc hS (∑ p ∈ A, gradedLocal_gc hS x p) n = if n ∈ A then gradedLocal_gc hS x n else 0 := by
  classical
  rw [gradedLocal_gc_sum]
  simp only [gradedLocal_gc_of_isHomogeneousOfDegree hS (gradedLocal_gc_isHomogeneousOfDegree hS x _) n]
  rw [Finset.sum_ite_eq]

private theorem gradedLocal_gc_mem {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    {I : Ideal S} (hI : IsHomogeneousIdealOf I) {x : S} (hx : x ∈ I) (l : Fin r → ℤ) :
    gradedLocal_gc hS x l ∈ I :=
  hI x hx l (hS x x.2 l)

private theorem gradedLocal_mem_of_gc_mem {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    {I : Ideal S} {x : S} (h : ∀ l ∈ (x : Laurent R r).coeff.support, gradedLocal_gc hS x l ∈ I) :
    x ∈ I := by
  rw [← gradedLocal_sum_gc hS x]
  exact Ideal.sum_mem _ h

private theorem gradedLocal_span_isHomogeneous {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) (G : Set S) (hG : ∀ g ∈ G, (g : Laurent R r).IsHomogeneous) :
    IsHomogeneousIdealOf (Ideal.span G) := by
  have key : ∀ x ∈ Ideal.span G, ∀ a : S, ∀ l, gradedLocal_gc hS (a * x) l ∈ Ideal.span G := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      intro a l
      obtain ⟨m, hm⟩ := hG g hg
      rw [gradedLocal_gc_mul_hom hS hm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hg)
    | zero =>
      intro a l
      rw [mul_zero, gradedLocal_gc_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      intro a l
      rw [mul_add, gradedLocal_gc_add]
      exact add_mem (hx a l) (hy a l)
    | smul b x _ hx =>
      intro a l
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (a * b) l
  intro x hx l _
  have := key x hx 1 l
  rw [one_mul] at this
  exact this

private theorem gradedLocal_eq_span_homogeneous {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) (I : Ideal S) (hI : IsHomogeneousIdealOf I) :
    I = Ideal.span {x | x ∈ I ∧ (x : Laurent R r).IsHomogeneous} := by
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 fun _ h => h.1)
  refine gradedLocal_mem_of_gc_mem hS fun l _ => Ideal.subset_span ?_
  exact ⟨gradedLocal_gc_mem hS hI hx l, l, gradedLocal_gc_isHomogeneousOfDegree hS x l⟩

end GradedLocalHelpers

private theorem gradedLocal_isPrime_of_homogeneous {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) (P : Ideal S) (hP : IsHomogeneousIdealOf P) (hne : P ≠ ⊤)
    (hmul : ∀ x y : S, (x : Laurent R r).IsHomogeneous → (y : Laurent R r).IsHomogeneous →
      x * y ∈ P → x ∈ P ∨ y ∈ P) : P.IsPrime := by
  classical
  refine ⟨hne, fun {a b} hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  set A := (a : Laurent R r).coeff.support.filter (fun p => gradedLocal_gc hS a p ∉ P) with hA
  set B := (b : Laurent R r).coeff.support.filter (fun p => gradedLocal_gc hS b p ∉ P) with hB
  set a' := ∑ p ∈ A, gradedLocal_gc hS a p with ha'
  set b' := ∑ q ∈ B, gradedLocal_gc hS b q with hb'
  have hrest : ∀ x : S, x - ∑ p ∈ (x : Laurent R r).coeff.support.filter
      (fun p => gradedLocal_gc hS x p ∉ P), gradedLocal_gc hS x p ∈ P := by
    intro x
    have := Finset.sum_filter_add_sum_filter_not (x : Laurent R r).coeff.support
      (fun p => gradedLocal_gc hS x p ∉ P) (gradedLocal_gc hS x)
    rw [gradedLocal_sum_gc] at this
    rw [sub_eq_iff_eq_add'.2 this.symm]
    refine Ideal.sum_mem _ fun p hp => ?_
    simpa using (Finset.mem_filter.1 hp).2
  have ha1 : a - a' ∈ P := hrest a
  have hb1 : b - b' ∈ P := hrest b
  have hab' : a' * b' ∈ P := by
    have : a' * b' = a * b - (a - a') * b - a' * (b - b') := by ring
    rw [this]
    exact sub_mem (sub_mem hab (Ideal.mul_mem_right _ _ ha1)) (Ideal.mul_mem_left _ _ hb1)
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply ha
    have : a' = 0 := by rw [ha', h, Finset.sum_empty]
    have h2 := ha1
    rwa [this, sub_zero] at h2
  have hBne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hb
    have : b' = 0 := by rw [hb', h, Finset.sum_empty]
    have h2 := hb1
    rwa [this, sub_zero] at h2
  obtain ⟨i, hiA, himax⟩ := Finset.exists_max_image A toLex hAne
  obtain ⟨j, hjB, hjmax⟩ := Finset.exists_max_image B toLex hBne
  have hcomp : gradedLocal_gc hS (a' * b') (i + j) = gradedLocal_gc hS a i * gradedLocal_gc hS b j := by
    rw [ha', Finset.sum_mul, gradedLocal_gc_sum]
    simp only [gradedLocal_gc_hom_mul hS (gradedLocal_gc_isHomogeneousOfDegree hS a _)]
    rw [Finset.sum_eq_single i]
    · rw [hb', gradedLocal_gc_sum_gc, add_sub_cancel_left, if_pos hjB]
    · intro p hp hpi
      rw [hb', gradedLocal_gc_sum_gc, if_neg, mul_zero]
      intro hmem
      have h1 : toLex p < toLex i := lt_of_le_of_ne (himax p hp) (fun h => hpi (toLex.injective h))
      have h2 := hjmax _ hmem
      have h3 : toLex (i + j - p) = toLex i + toLex j - toLex p := rfl
      rw [h3] at h2
      have h4 : toLex j < toLex i + toLex j - toLex p := by
        rw [lt_sub_iff_add_lt, add_comm]
        exact add_lt_add_left h1 _
      exact absurd h2 (not_le.2 h4)
    · intro h
      exact absurd hiA h
  have hmemP : gradedLocal_gc hS a i * gradedLocal_gc hS b j ∈ P := by
    rw [← hcomp]
    exact gradedLocal_gc_mem hS hP hab' _
  rcases hmul _ _ ⟨i, gradedLocal_gc_isHomogeneousOfDegree hS a i⟩
      ⟨j, gradedLocal_gc_isHomogeneousOfDegree hS b j⟩ hmemP with h | h
  · exact (Finset.mem_filter.1 hiA).2 h
  · exact (Finset.mem_filter.1 hjB).2 h

theorem homogeneousCore_isPrime {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (Q : Ideal S) [Q.IsPrime] :
    (homogeneousCore Q).IsPrime ∧ IsHomogeneousIdealOf (homogeneousCore Q) ∧
      degreeSet (homogeneousCore Q) = degreeSet Q := by
  have hH : IsHomogeneousIdealOf (homogeneousCore Q) :=
    gradedLocal_span_isHomogeneous hS _ fun _ h => h.2
  have hmemQ : ∀ x : S, (x : Laurent R r).IsHomogeneous → (x ∈ homogeneousCore Q ↔ x ∈ Q) :=
    fun x hx => ⟨fun h => homogeneousCore_le Q h, fun h => Ideal.subset_span ⟨h, hx⟩⟩
  refine ⟨?_, hH, ?_⟩
  · refine gradedLocal_isPrime_of_homogeneous hS _ hH ?_ ?_
    · exact fun h => Ideal.IsPrime.ne_top' (top_le_iff.1 (h ▸ homogeneousCore_le Q))
    · intro x y hx hy hxy
      obtain ⟨l, hl⟩ := hx
      obtain ⟨m, hm⟩ := hy
      have hxy' : (x * y : S) ∈ Q := homogeneousCore_le Q hxy
      rcases Ideal.IsPrime.mem_or_mem ‹_› hxy' with h | h
      · exact Or.inl ((hmemQ x ⟨l, hl⟩).2 h)
      · exact Or.inr ((hmemQ y ⟨m, hm⟩).2 h)
  · ext l
    constructor
    · rintro ⟨x, hx, hxQ⟩
      exact ⟨x, hx, fun h => hxQ ((hmemQ x ⟨l, hx⟩).2 h)⟩
    · rintro ⟨x, hx, hxQ⟩
      exact ⟨x, hx, fun h => hxQ ((hmemQ x ⟨l, hx⟩).1 h)⟩

theorem degreeSet_antitone {S : Subalgebra R (Laurent R r)} {Q Q' : Ideal S} (h : Q ≤ Q') :
    degreeSet Q' ⊆ degreeSet Q := by
  rintro l ⟨x, hx, hxQ⟩
  exact ⟨x, hx, fun hx' => hxQ (h hx')⟩

private def gradedLocal_sat {S : Subalgebra R (Laurent R r)} (q I : Ideal S) [q.IsPrime] : Ideal S where
  carrier := {y | ∃ t : S, (t : Laurent R r).IsHomogeneous ∧ t ∉ q ∧ t * y ∈ I}
  add_mem' := by
    rintro y₁ y₂ ⟨t₁, ⟨d₁, hd₁⟩, ht₁, hy₁⟩ ⟨t₂, ⟨d₂, hd₂⟩, ht₂, hy₂⟩
    refine ⟨t₁ * t₂, ⟨d₁ + d₂, ?_⟩, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ht₁ ht₂, ?_⟩
    · rw [Subalgebra.coe_mul]
      exact isHomogeneousOfDegree_mul hd₁ hd₂
    · have : t₁ * t₂ * (y₁ + y₂) = t₂ * (t₁ * y₁) + t₁ * (t₂ * y₂) := by ring
      rw [this]
      exact add_mem (Ideal.mul_mem_left _ _ hy₁) (Ideal.mul_mem_left _ _ hy₂)
  zero_mem' := by
    refine ⟨1, ⟨0, ?_⟩, (Ideal.ne_top_iff_one q).1 Ideal.IsPrime.ne_top', by simp⟩
    rw [Subalgebra.coe_one, AddMonoidAlgebra.one_def]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  smul_mem' := by
    rintro c y ⟨t, ht, htq, hty⟩
    refine ⟨t, ht, htq, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hty

theorem exists_homogeneous_mul_mem_of_mul_mem {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) (q : Ideal S) [q.IsPrime] (hq : IsHomogeneousIdealOf q)
    (I : Ideal S) (hI : IsHomogeneousIdealOf I) {s x : S} (hs : s ∉ q) (hsx : s * x ∈ I) :
    ∃ t : S, (t : Laurent R r).IsHomogeneous ∧ t ∉ q ∧ t * x ∈ I := by
  classical
  set J := gradedLocal_sat q I with hJdef
  have hIJ : ∀ y, y ∈ I → y ∈ J := by
    intro y hy
    refine ⟨1, ⟨0, ?_⟩, (Ideal.ne_top_iff_one q).1 Ideal.IsPrime.ne_top', by rwa [one_mul]⟩
    rw [Subalgebra.coe_one, AddMonoidAlgebra.one_def]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  have hJh : ∀ y, y ∈ J → ∀ l, gradedLocal_gc hS y l ∈ J := by
    rintro y ⟨t, ⟨d, hd⟩, htq, hty⟩ l
    refine ⟨t, ⟨d, hd⟩, htq, ?_⟩
    have := gradedLocal_gc_mem hS hI hty (l + d)
    rwa [gradedLocal_gc_hom_mul hS hd, add_sub_cancel_right] at this
  have hJinj : ∀ t : S, (t : Laurent R r).IsHomogeneous → t ∉ q → ∀ y, t * y ∈ J → y ∈ J := by
    rintro t ⟨d, hd⟩ htq y ⟨t', ⟨d', hd'⟩, ht'q, hty⟩
    refine ⟨t' * t, ⟨d' + d, ?_⟩, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ht'q htq, ?_⟩
    · rw [Subalgebra.coe_mul]
      exact isHomogeneousOfDegree_mul hd' hd
    · rwa [mul_assoc]

  obtain ⟨l₀, hl₀q⟩ : ∃ l₀, gradedLocal_gc hS s l₀ ∉ q := by
    by_contra h
    push Not at h
    exact hs (gradedLocal_mem_of_gc_mem hS fun l _ => h l)
  let bad : S → Finset (Fin r → ℤ) := fun y =>
    (y : Laurent R r).coeff.support.filter (fun p => gradedLocal_gc hS y p ∉ J)
  suffices key : ∀ n, ∀ y : S, (bad y).card = n → s * y ∈ J → y ∈ J by
    exact key _ x rfl (hIJ _ hsx)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hyn hsy
  by_contra hyJ
  have hbadne : (bad y).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hyJ
    refine gradedLocal_mem_of_gc_mem hS fun p hp => ?_
    by_contra hpJ
    have : p ∈ bad y := Finset.mem_filter.2 ⟨hp, hpJ⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty p)
  obtain ⟨m, hmbad, hmmax⟩ := Finset.exists_max_image (bad y) toLex hbadne
  have hmJ : gradedLocal_gc hS y m ∉ J := (Finset.mem_filter.1 hmbad).2

  have habove : ∀ p, toLex m < toLex p → gradedLocal_gc hS y p ∈ J := by
    intro p hp
    by_contra hpJ
    have hps : p ∈ (y : Laurent R r).coeff.support := by
      by_contra hns
      apply hpJ
      rw [gradedLocal_gc_of_coeff_eq_zero hS (Finsupp.notMem_support_iff.1 hns)]
      exact zero_mem _
    exact absurd (hmmax p (Finset.mem_filter.2 ⟨hps, hpJ⟩)) (not_le.2 hp)
  set U := (s : Laurent R r).coeff.support.filter (fun l => gradedLocal_gc hS s l * y ∉ J) with hU
  have hUne : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hl₀s : l₀ ∈ (s : Laurent R r).coeff.support := by
      by_contra hns
      apply hl₀q
      rw [gradedLocal_gc_of_coeff_eq_zero hS (Finsupp.notMem_support_iff.1 hns)]
      exact zero_mem _
    have hl₀J : gradedLocal_gc hS s l₀ * y ∈ J := by
      by_contra hJ'
      have : l₀ ∈ U := Finset.mem_filter.2 ⟨hl₀s, hJ'⟩
      rw [h] at this
      exact absurd this (Finset.notMem_empty _)
    exact hyJ (hJinj _ ⟨l₀, gradedLocal_gc_isHomogeneousOfDegree hS s l₀⟩ hl₀q y hl₀J)
  obtain ⟨i, hiU, himax⟩ := Finset.exists_max_image U toLex hUne
  have his : i ∈ (s : Laurent R r).coeff.support := (Finset.mem_filter.1 hiU).1
  have hiJ : gradedLocal_gc hS s i * y ∉ J := (Finset.mem_filter.1 hiU).2

  have hexp : gradedLocal_gc hS (s * y) (i + m) = ∑ l ∈ (s : Laurent R r).coeff.support,
      gradedLocal_gc hS s l * gradedLocal_gc hS y (i + m - l) := by
    conv_lhs => rw [← gradedLocal_sum_gc hS s]
    rw [Finset.sum_mul, gradedLocal_gc_sum]
    exact Finset.sum_congr rfl fun l _ =>
      gradedLocal_gc_hom_mul hS (gradedLocal_gc_isHomogeneousOfDegree hS s l) _ _
  have hother : ∀ l ∈ (s : Laurent R r).coeff.support.erase i,
      gradedLocal_gc hS s l * gradedLocal_gc hS y (i + m - l) ∈ J := by
    intro l hl
    obtain ⟨hli, hls⟩ := Finset.mem_erase.1 hl
    rcases lt_or_gt_of_ne (fun h : toLex l = toLex i => hli (toLex.injective h)) with hlt | hgt
    · refine Ideal.mul_mem_left _ _ (habove _ ?_)
      have h3 : toLex (i + m - l) = toLex i + toLex m - toLex l := rfl
      rw [h3, lt_sub_iff_add_lt, add_comm]
      exact add_lt_add_left hlt _
    · have hlU : l ∉ U := fun h => absurd (himax l h) (not_le.2 hgt)
      have hlJ : gradedLocal_gc hS s l * y ∈ J := by
        by_contra h
        exact hlU (Finset.mem_filter.2 ⟨hls, h⟩)
      have := hJh _ hlJ (i + m)
      rwa [gradedLocal_gc_hom_mul hS (gradedLocal_gc_isHomogeneousOfDegree hS s l)] at this
  have hkey : gradedLocal_gc hS s i * gradedLocal_gc hS y m ∈ J := by
    have h1 := hJh _ hsy (i + m)
    rw [hexp, ← Finset.add_sum_erase _ _ his, add_sub_cancel_left] at h1
    have h2 := sub_mem h1 (Ideal.sum_mem _ hother)
    rwa [add_sub_cancel_right] at h2

  set y₂ := gradedLocal_gc hS s i * y with hy₂
  have hgc₂ : ∀ p, gradedLocal_gc hS y₂ p = gradedLocal_gc hS s i * gradedLocal_gc hS y (p - i) :=
    fun p => gradedLocal_gc_hom_mul hS (gradedLocal_gc_isHomogeneousOfDegree hS s i) _ _
  have hcard : (bad y₂).card < n := by
    rw [← hyn]
    have hle : (bad y₂).card ≤ ((bad y).erase m).card := by
      refine Finset.card_le_card_of_injOn (fun p => p - i) ?_ ?_
      · intro p hp
        have hpJ : gradedLocal_gc hS y₂ p ∉ J := (Finset.mem_filter.1 hp).2
        rw [hgc₂] at hpJ
        have hyp : gradedLocal_gc hS y (p - i) ∉ J := fun h => hpJ (Ideal.mul_mem_left _ _ h)
        refine Finset.mem_erase.2 ⟨fun h => hpJ (by
          have h' : p - i = m := h
          rw [h']
          exact hkey), Finset.mem_filter.2 ⟨?_, hyp⟩⟩
        by_contra hns
        apply hyp
        rw [gradedLocal_gc_of_coeff_eq_zero hS (Finsupp.notMem_support_iff.1 hns)]
        exact zero_mem _
      · intro p _ p' _ h
        exact sub_left_inj.1 h
    rw [Finset.card_erase_of_mem hmbad] at hle
    have : 0 < (bad y).card := Finset.card_pos.2 hbadne
    omega
  have hsy₂ : s * y₂ ∈ J := by
    rw [hy₂, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hsy
  exact hiJ (ih _ hcard y₂ rfl hsy₂)

theorem span_homogeneous_eq_maximalIdeal {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (q : Ideal S) [q.IsPrime] (hq : IsHomogeneousIdealOf q) :
    Ideal.span {a | ∃ h : S, h ∈ q ∧ (h : Laurent R r).IsHomogeneous ∧
        algebraMap S (Localization.AtPrime q) h = a} =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)]
  rw [congrArg (Ideal.map (algebraMap S (Localization.AtPrime q)))
    (gradedLocal_eq_span_homogeneous hS q hq), Ideal.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨h, hhq, hh, rfl⟩
    exact ⟨h, ⟨hhq, hh⟩, rfl⟩
  · rintro ⟨h, ⟨hhq, hh⟩, rfl⟩
    exact ⟨h, hhq, hh, rfl⟩

private def gradedLocal_classIdeal {S : Subalgebra R (Laurent R r)} (q : Ideal S)
    (L : AddSubgroup (Fin r → ℤ)) (c : (Fin r → ℤ) ⧸ L) : Ideal S :=
  Ideal.span {h | h ∈ q ∧ ∃ l, (h : Laurent R r).IsHomogeneousOfDegree l ∧
    (QuotientAddGroup.mk l : (Fin r → ℤ) ⧸ L) = c}

private theorem gradedLocal_classIdeal_mul {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) (q : Ideal S) [q.IsPrime] (L : AddSubgroup (Fin r → ℤ))
    (hL : degreeGroup q ≤ L) (c : (Fin r → ℤ) ⧸ L) (zz : S) (hzz : zz ∈ gradedLocal_classIdeal q L c)
    (a : S) : ∃ z' : S, (∀ d, (QuotientAddGroup.mk d : (Fin r → ℤ) ⧸ L) ≠ c →
      (z' : Laurent R r).coeff d = 0) ∧ a * zz - z' ∈ q ^ 2 := by
  classical
  unfold gradedLocal_classIdeal at hzz
  induction hzz using Submodule.span_induction generalizing a with
  | mem h hh =>
    obtain ⟨hhq, l, hl, hlc⟩ := hh
    refine ⟨∑ p ∈ (a : Laurent R r).coeff.support.filter (fun p => gradedLocal_gc hS a p ∉ q),
      gradedLocal_gc hS a p * h, ?_, ?_⟩
    · intro d hd
      rw [AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpq := (Finset.mem_filter.1 hp).2
      have hpL : p ∈ L := hL (AddSubgroup.subset_closure
        ⟨gradedLocal_gc hS a p, gradedLocal_gc_isHomogeneousOfDegree hS a p, hpq⟩)
      have hhom : ((gradedLocal_gc hS a p * h : S) : Laurent R r).IsHomogeneousOfDegree (p + l) := by
        rw [Subalgebra.coe_mul]
        exact isHomogeneousOfDegree_mul (gradedLocal_gc_isHomogeneousOfDegree hS a p) hl
      refine hhom d fun hdpl => hd ?_
      rw [hdpl, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff p).2 hpL, zero_add, hlc]
    · have e1 : a * h = ∑ p ∈ (a : Laurent R r).coeff.support, gradedLocal_gc hS a p * h := by
        conv_lhs => rw [← gradedLocal_sum_gc hS a]
        rw [Finset.sum_mul]
      rw [e1, ← Finset.sum_filter_add_sum_filter_not (a : Laurent R r).coeff.support
        (fun p => gradedLocal_gc hS a p ∉ q) (fun p => gradedLocal_gc hS a p * h),
        add_sub_cancel_left]
      refine Ideal.sum_mem _ fun p hp => ?_
      have hpq : gradedLocal_gc hS a p ∈ q := by simpa using (Finset.mem_filter.1 hp).2
      rw [pow_two]
      exact Ideal.mul_mem_mul hpq hhq
  | zero =>
    exact ⟨0, fun d _ => by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨zx, hzx1, hzx2⟩ := hx a
    obtain ⟨zy, hzy1, hzy2⟩ := hy a
    refine ⟨zx + zy, fun d hd => ?_, ?_⟩
    · simp [hzx1 d hd, hzy1 d hd]
    · have : a * (x + y) - (zx + zy) = (a * x - zx) + (a * y - zy) := by ring
      rw [this]
      exact add_mem hzx2 hzy2
  | smul b x _ hx =>
    obtain ⟨z', h1, h2⟩ := hx (a * b)
    exact ⟨z', h1, by rwa [smul_eq_mul, ← mul_assoc]⟩

theorem mem_maximalIdeal_sq_of_sum_mem {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (q : Ideal S) [q.IsPrime] (hq : IsHomogeneousIdealOf q) (L : AddSubgroup (Fin r → ℤ))
    (hL : degreeGroup q ≤ L) (F : Finset ((Fin r → ℤ) ⧸ L))
    (y : (Fin r → ℤ) ⧸ L → Localization.AtPrime q)
    (hy : ∀ c ∈ F, y c ∈ Ideal.span {a | ∃ h : S, h ∈ q ∧ ∃ l, (h : Laurent R r).IsHomogeneousOfDegree l ∧
        (QuotientAddGroup.mk l : (Fin r → ℤ) ⧸ L) = c ∧ algebraMap S (Localization.AtPrime q) h = a})
    (hsum : ∑ c ∈ F, y c ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2) :
    ∀ c ∈ F, y c ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2 := by
  classical
  have hq2 : IsHomogeneousIdealOf (q ^ 2) := by
    rw [pow_two, gradedLocal_eq_span_homogeneous hS q hq, Ideal.span_mul_span']
    refine gradedLocal_span_isHomogeneous hS _ ?_
    rintro _ ⟨a, ⟨-, ⟨da, hda⟩⟩, b, ⟨-, ⟨db, hdb⟩⟩, rfl⟩
    refine ⟨da + db, ?_⟩
    rw [Subalgebra.coe_mul]
    exact isHomogeneousOfDegree_mul hda hdb
  have hmap2 : (q ^ 2).map (algebraMap S (Localization.AtPrime q)) = IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2 := by
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)]
  have crit : ∀ z : S, algebraMap S (Localization.AtPrime q) z ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2 →
      ∃ t : S, (t : Laurent R r).IsHomogeneous ∧ t ∉ q ∧ t * z ∈ q ^ 2 := by
    intro z hz
    rw [← hmap2] at hz
    obtain ⟨⟨w, u⟩, hwu⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q)).1 hz
    rw [← map_mul, IsLocalization.eq_iff_exists q.primeCompl] at hwu
    obtain ⟨c, hc⟩ := hwu
    have hcu : (c : S) * u ∉ q := fun h' => (Ideal.IsPrime.mem_or_mem ‹_› h').elim c.2 u.2
    have hcuz : ((c : S) * u) * z ∈ q ^ 2 := by
      have : ((c : S) * u) * z = (c : S) * (z * u) := by ring
      rw [this, hc]
      exact Ideal.mul_mem_left _ _ w.2
    exact exists_homogeneous_mul_mem_of_mul_mem hS q hq _ hq2 hcu hcuz
  have hV : ∀ c ∈ F, ∃ z u : S, z ∈ gradedLocal_classIdeal q L c ∧ u ∉ q ∧
      y c * algebraMap S (Localization.AtPrime q) u = algebraMap S (Localization.AtPrime q) z := by
    intro c hc
    have h1 := hy c hc
    have h2 : Ideal.span {a | ∃ h : S, h ∈ q ∧ ∃ l, (h : Laurent R r).IsHomogeneousOfDegree l ∧
        (QuotientAddGroup.mk l : (Fin r → ℤ) ⧸ L) = c ∧ algebraMap S (Localization.AtPrime q) h = a} =
        (gradedLocal_classIdeal q L c).map (algebraMap S (Localization.AtPrime q)) := by
      rw [gradedLocal_classIdeal, Ideal.map_span]
      congr 1
      ext a
      constructor
      · rintro ⟨h, hhq, l, hl, hlc, rfl⟩
        exact ⟨h, ⟨hhq, l, hl, hlc⟩, rfl⟩
      · rintro ⟨h, ⟨hhq, l, hl, hlc⟩, rfl⟩
        exact ⟨h, hhq, l, hl, hlc, rfl⟩
    rw [h2] at h1
    obtain ⟨⟨z, u⟩, hzu⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q)).1 h1
    exact ⟨z, u, z.2, u.2, hzu⟩
  choose! z u hzK huq hyu using hV
  set Uu := ∏ c ∈ F, u c with hUu
  have hUq : Uu ∉ q := by
    have : Uu ∈ q.primeCompl := prod_mem fun c hc => Ideal.mem_primeCompl_iff.2 (huq c hc)
    exact Ideal.mem_primeCompl_iff.1 this
  set w : (Fin r → ℤ) ⧸ L → S := fun c => z c * ∏ c' ∈ F.erase c, u c' with hw
  have hwK : ∀ c ∈ F, w c ∈ gradedLocal_classIdeal q L c :=
    fun c hc => Ideal.mul_mem_right _ _ (hzK c hc)
  have hyw : ∀ c ∈ F, y c * algebraMap S (Localization.AtPrime q) Uu = algebraMap S (Localization.AtPrime q) (w c) := by
    intro c hc
    rw [hUu, ← Finset.mul_prod_erase F u hc, map_mul, ← mul_assoc, hyu c hc, ← map_mul]
  have hsumw : algebraMap S (Localization.AtPrime q) (∑ c ∈ F, w c) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2 := by
    rw [RingHom.map_finsetSum, ← Finset.sum_congr rfl hyw, ← Finset.sum_mul]
    exact Ideal.mul_mem_right _ _ hsum
  obtain ⟨t, -, htq, htw⟩ := crit _ hsumw
  have hz' : ∀ c ∈ F, ∃ z' : S, (∀ d, (QuotientAddGroup.mk d : (Fin r → ℤ) ⧸ L) ≠ c →
      (z' : Laurent R r).coeff d = 0) ∧ t * w c - z' ∈ q ^ 2 :=
    fun c hc => gradedLocal_classIdeal_mul hS q L hL c (w c) (hwK c hc) t
  choose! zc hzc1 hzc2 using hz'
  have hsumz : ∑ c ∈ F, zc c ∈ q ^ 2 := by
    have : ∑ c ∈ F, zc c = t * ∑ c ∈ F, w c - ∑ c ∈ F, (t * w c - zc c) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [this]
    exact sub_mem htw (Ideal.sum_mem _ fun c hc => hzc2 c hc)
  have hzcq : ∀ c ∈ F, zc c ∈ q ^ 2 := by
    intro c hc
    refine gradedLocal_mem_of_gc_mem hS fun d hd => ?_
    have hdc : (QuotientAddGroup.mk d : (Fin r → ℤ) ⧸ L) = c := by
      by_contra hne
      exact (Finsupp.mem_support_iff.1 hd) (hzc1 c hc d hne)
    have h1 := gradedLocal_gc_mem hS hq2 hsumz d
    rw [gradedLocal_gc_sum, Finset.sum_eq_single c] at h1
    · exact h1
    · intro c' hc' hne
      exact gradedLocal_gc_of_coeff_eq_zero hS (hzc1 c' hc' d fun h => hne (h.symm.trans hdc))
    · intro hcF
      exact absurd hc hcF
  intro c hc
  have htwc : t * w c ∈ q ^ 2 := by
    have := add_mem (hzc2 c hc) (hzcq c hc)
    rwa [sub_add_cancel] at this
  have hunit_t : IsUnit (algebraMap S (Localization.AtPrime q) t) :=
    IsLocalization.map_units (Localization.AtPrime q) (⟨t, Ideal.mem_primeCompl_iff.2 htq⟩ : q.primeCompl)
  have hunit_U : IsUnit (algebraMap S (Localization.AtPrime q) Uu) :=
    IsLocalization.map_units (Localization.AtPrime q) (⟨Uu, Ideal.mem_primeCompl_iff.2 hUq⟩ : q.primeCompl)
  have h1 : algebraMap S (Localization.AtPrime q) (t * w c) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2 := by
    rw [← hmap2]
    exact Ideal.mem_map_of_mem _ htwc
  rw [map_mul, Ideal.unit_mul_mem_iff_mem _ hunit_t, ← hyw c hc,
    Ideal.mul_unit_mem_iff_mem _ hunit_U] at h1
  exact h1

theorem span_eq_maximalIdeal_of_le_sup_sq {S : Subalgebra R (Laurent R r)} [IsNoetherianRing S]
    (q : Ideal S) [q.IsPrime] {e : ℕ} (t : Fin e → S)
    (ht : IsLocalRing.maximalIdeal (Localization.AtPrime q) ≤
      Ideal.span (Set.range (fun i => algebraMap S (Localization.AtPrime q) (t i))) ⊔
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2)
    (htq : ∀ i, t i ∈ q) :
    Ideal.span (Set.range (fun i => algebraMap S (Localization.AtPrime q) (t i))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
  have := IsLocalization.isNoetherianRing q.primeCompl (Localization.AtPrime q) inferInstance
  refine localNakayama_span_eq_maximalIdeal _ ?_ ht
  rintro _ ⟨i, rfl⟩
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 (htq i)

theorem exists_homogeneous_expression {S : Subalgebra R (Laurent R r)} [IsNoetherianRing S]
    (hS : IsGradedSubalgebra S) (q : Ideal S) [q.IsPrime] (hq : IsHomogeneousIdealOf q) {e : ℕ}
    (t : Fin e → S) (dt : Fin e → (Fin r → ℤ))
    (ht : ∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (dt i)) (htq : ∀ i, t i ∈ q)
    (hspan : Ideal.span (Set.range (fun i => algebraMap S (Localization.AtPrime q) (t i))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q))
    (h : S) (l : Fin r → ℤ) (hh : (h : Laurent R r).IsHomogeneousOfDegree l) (hhq : h ∈ q) :
    ∃ (s : S) (m : Fin r → ℤ) (g : Fin e → S), (s : Laurent R r).IsHomogeneousOfDegree m ∧ s ∉ q ∧
      (∀ i, (g i : Laurent R r).IsHomogeneousOfDegree (l + m - dt i)) ∧ s * h = ∑ i, g i * t i := by
  classical
  have hIh : IsHomogeneousIdealOf (Ideal.span (Set.range t)) := by
    refine gradedLocal_span_isHomogeneous hS _ ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨dt i, ht i⟩
  have hmax : algebraMap S (Localization.AtPrime q) h ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime q) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 hhq
  rw [← hspan, Set.range_comp', ← Ideal.map_span] at hmax
  obtain ⟨⟨w, u⟩, hwu⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl _).1 hmax
  rw [← map_mul, IsLocalization.eq_iff_exists q.primeCompl] at hwu
  obtain ⟨c, hc⟩ := hwu
  have hcu : (c : S) * u ∉ q := fun h' => (Ideal.IsPrime.mem_or_mem ‹_› h').elim c.2 u.2
  have hcuh : ((c : S) * u) * h ∈ Ideal.span (Set.range t) := by
    have : ((c : S) * u) * h = (c : S) * (h * u) := by ring
    rw [this, hc]
    exact Ideal.mul_mem_left _ _ w.2
  obtain ⟨s, ⟨m, hm⟩, hsq, hsh⟩ :=
    exists_homogeneous_mul_mem_of_mul_mem hS q hq _ hIh hcu hcuh
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hsh
  have hshom : ((s * h : S) : Laurent R r).IsHomogeneousOfDegree (l + m) := by
    rw [Subalgebra.coe_mul, mul_comm]
    exact isHomogeneousOfDegree_mul hh hm
  refine ⟨s, m, fun i => gradedLocal_gc hS (b i) (l + m - dt i), hm, hsq,
    fun i => gradedLocal_gc_isHomogeneousOfDegree hS _ _, ?_⟩
  have := gradedLocal_gc_of_isHomogeneousOfDegree hS hshom (l + m)
  rw [if_pos rfl] at this
  rw [← this, ← hb, gradedLocal_gc_sum]
  exact Finset.sum_congr rfl fun i _ => gradedLocal_gc_mul_hom hS (ht i) _ _

end LargeCharacteristic

end
