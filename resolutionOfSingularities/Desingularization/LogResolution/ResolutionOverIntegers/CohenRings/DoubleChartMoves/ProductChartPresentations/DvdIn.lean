import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ComponentEquationCompatibility
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.CoordinateHyperplane

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def DvdIn (R : Subalgebra k K) (x y : K) : Prop := ∃ c ∈ R, y = x * c

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem isUnitIn_mul_iff {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    IsUnitIn R (x * y) ↔ IsUnitIn R x ∧ IsUnitIn R y := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
    refine ⟨⟨hx, hx0, ?_⟩, ⟨hy, hy0, ?_⟩⟩
    · have : x⁻¹ = y * (x * y)⁻¹ := by field_simp
      rw [this]; exact R.mul_mem hy hinv
    · have : y⁻¹ = x * (x * y)⁻¹ := by field_simp
      rw [this]; exact R.mul_mem hx hinv
  · rintro ⟨⟨-, hx0, hxi⟩, ⟨-, hy0, hyi⟩⟩
    refine ⟨R.mul_mem hx hy, mul_ne_zero hx0 hy0, ?_⟩
    rw [mul_inv]; exact R.mul_mem hxi hyi

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact (isUnitIn_mul_iff hx.1 (isUnitIn_inv hy).1).2 ⟨hx, isUnitIn_inv hy⟩

theorem mul_mem_nonUnits {R : Subalgebra k K} {x y : K} (hx : x ∈ nonUnitsIn R) (hy : y ∈ R) : x * y ∈ nonUnitsIn R :=
  ⟨R.mul_mem hx.1 hy, fun h => hx.2 ((isUnitIn_mul_iff hx.1 hy).1 h).1⟩

theorem localizationAt_anti {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q :=
  Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    (fun _ ⟨b, hb, e⟩ => Algebra.subset_adjoin (Or.inr ⟨b, fun hq => hb (h hq), e⟩)))

theorem isUnitIn_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (b : A) :
    IsUnitIn (localizationAt A p) (b : K) ↔ b ∉ p := by
  constructor
  · rintro ⟨-, hb0, hinv⟩ hbP
    obtain ⟨a, c, hc, hac⟩ := (mem_localizationAt_iff hp).1 hinv
    have hc0 := coe_ne_zero_of_not_mem hc
    have h1 : ((b * a : A) : K) = (c : K) := by
      push_cast
      have : (b : K) * (b : K)⁻¹ = 1 := mul_inv_cancel₀ hb0
      rw [hac, mul_div_assoc', div_eq_one_iff_eq hc0] at this
      exact this
    exact hc ((Subtype.ext h1 : b * a = c) ▸ p.mul_mem_right a hbP)
  · exact isUnitIn_localizationAt_of_not_mem

theorem mem_nonUnits_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {y : K} :
    y ∈ nonUnitsIn (localizationAt A p) ↔ ∃ a b : A, a ∈ p ∧ b ∉ p ∧ y = a / b := by
  constructor
  · rintro ⟨hy, hU⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hy
    refine ⟨a, b, by_contra fun ha => hU (isUnitIn_div (isUnitIn_localizationAt_of_not_mem ha) (isUnitIn_localizationAt_of_not_mem hb)), hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨(mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩, fun hU => ?_⟩
    have : IsUnitIn (localizationAt A p) (((a : A) : K) / b * b) :=
      (isUnitIn_mul_iff hU.1 (le_localizationAt A p b.2)).2 ⟨hU, isUnitIn_localizationAt_of_not_mem hb⟩
    rw [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)] at this
    exact (isUnitIn_localizationAt_iff hp a).1 this ha

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {A : Subalgebra k K} {p : Ideal A} {x : A}

theorem dvdIn_of_mem_span_singleton {R : Subalgebra k K} (hAR : A ≤ R) {a : A} (ha : a ∈ Ideal.span {x}) : DvdIn R x a := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  exact ⟨c, hAR c.2, by push_cast; ring⟩

theorem mem_span_singleton_of_dvdIn (hp : p.IsPrime) (hx : (Ideal.span {x}).IsPrime) (hxp : x ∈ p) {a : A}
    (h : DvdIn (localizationAt A p) x a) : a ∈ Ideal.span {x} := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨f, g, hg, rfl⟩ := (mem_localizationAt_iff hp).1 hc
  have hgx : g ∉ Ideal.span {x} := fun h => hg ((Ideal.span_le.2 (Set.singleton_subset_iff.2 hxp)) h)
  have e' : a * g = f * x := Subtype.ext (by
    push_cast; rw [e]; field_simp [coe_ne_zero_of_not_mem hg])
  have : a * g ∈ Ideal.span {x} := e' ▸ Ideal.mul_mem_left _ f (Ideal.mem_span_singleton_self x)
  exact (hx.mem_or_mem this).resolve_right hgx

theorem dvdIn_or_of_dvdIn_mul (hp : p.IsPrime) (hx : (Ideal.span {x}).IsPrime) (hxp : x ∈ p) {y₁ y₂ : K}
    (h₁ : y₁ ∈ localizationAt A p) (h₂ : y₂ ∈ localizationAt A p) (h : DvdIn (localizationAt A p) x (y₁ * y₂)) :
    DvdIn (localizationAt A p) x y₁ ∨ DvdIn (localizationAt A p) x y₂ := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := (mem_localizationAt_iff hp).1 h₁
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := (mem_localizationAt_iff hp).1 h₂
  obtain ⟨c, hc, e⟩ := h
  have h12 : DvdIn (localizationAt A p) x ((a₁ * a₂ : A) : K) := by
    refine ⟨c * (b₁ * b₂), (localizationAt A p).mul_mem hc (le_localizationAt A p (b₁ * b₂).2), ?_⟩
    push_cast
    have : ((a₁ : K) * a₂) = (a₁ / b₁ * (a₂ / b₂)) * (b₁ * b₂) := by field_simp [coe_ne_zero_of_not_mem hb₁, coe_ne_zero_of_not_mem hb₂]
    rw [this, e]; ring
  have hm := mem_span_singleton_of_dvdIn hp hx hxp h12
  rcases hx.mem_or_mem hm with h | h
  · left
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨(d : K) / b₁, (mem_localizationAt_iff hp).2 ⟨d, b₁, hb₁, rfl⟩, by push_cast; ring⟩
  · right
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨(d : K) / b₂, (mem_localizationAt_iff hp).2 ⟨d, b₂, hb₂, rfl⟩, by push_cast; ring⟩

theorem coe_mem_nonUnits_localizationAt (hp : p.IsPrime) (hxp : x ∈ p) : (x : K) ∈ nonUnitsIn (localizationAt A p) :=
  (mem_nonUnits_localizationAt_iff hp).2 ⟨x, 1, hxp, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h), by simp⟩

theorem not_dvdIn_one (hp : p.IsPrime) (hxp : x ∈ p) : ¬ DvdIn (localizationAt A p) x 1 := by
  rintro ⟨c, hc, e⟩
  exact (mul_mem_nonUnits (coe_mem_nonUnits_localizationAt hp hxp) hc).2 (e ▸ ⟨one_mem _, one_ne_zero, by simp⟩)

theorem dvdIn_of_dvdIn_pow (hp : p.IsPrime) (hx : (Ideal.span {x}).IsPrime) (hxp : x ∈ p) {y : K} (hy : y ∈ localizationAt A p) :
    ∀ n : ℕ, DvdIn (localizationAt A p) x (y ^ n) → DvdIn (localizationAt A p) x y
  | 0, h => absurd (by simpa using h) (not_dvdIn_one hp hxp)
  | n + 1, h => by
    rw [pow_succ] at h
    exact (dvdIn_or_of_dvdIn_mul hp hx hxp (pow_mem hy n) hy h).elim (dvdIn_of_dvdIn_pow hp hx hxp hy n) id

theorem exists_dvdIn_of_dvdIn_prod (hp : p.IsPrime) (hx : (Ideal.span {x}).IsPrime) (hxp : x ∈ p) {ι : Type*} (s : Finset ι)
    (f : ι → K) (hf : ∀ j, f j ∈ localizationAt A p) (h : DvdIn (localizationAt A p) x (∏ j ∈ s, f j)) :
    ∃ j ∈ s, DvdIn (localizationAt A p) x (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (by simpa using h) (not_dvdIn_one hp hxp)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj] at h
    rcases dvdIn_or_of_dvdIn_mul hp hx hxp (hf j) (prod_mem fun i _ => hf i) h with h | h
    · exact ⟨j, Finset.mem_insert_self j s, h⟩
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, h⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_span_singleton_of_eq_mul_isUnitIn {B : Subalgebra k K} {Q : Ideal B} (hQ : Q.IsPrime) {a1 a2 : B} (h1 : (Ideal.span {a1}).IsPrime)
    (ha1 : a1 ∈ Q) {u : K} (hu : IsUnitIn (localizationAt B Q) u) (e : (a2 : K) = a1 * u) : a2 ∈ Ideal.span {a1} := by
  obtain ⟨s, t, ht, rfl⟩ := (mem_localizationAt_iff hQ).1 hu.1
  have e2 : a2 * t = s * a1 := Subtype.ext (by push_cast; rw [e]; field_simp [coe_ne_zero_of_not_mem ht])
  have : a2 * t ∈ Ideal.span {a1} := e2 ▸ Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rcases h1.mem_or_mem this with h | h
  · exact h
  · exact absurd ((Ideal.span_le.2 (Set.singleton_subset_iff.2 ha1)) h) ht

theorem algebraMap_mem_nonUnits_of_mem_comapBase {K' : Type u} [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    {R : Subalgebra k K'} {y : K} (h : y ∈ nonUnitsIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R)) : algebraMap K K' y ∈ nonUnitsIn R := by
  refine ⟨h.1, fun hu => h.2 ?_⟩
  unfold IsUnitIn at hu ⊢
  refine ⟨h.1, fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩
  show algebraMap K K' y⁻¹ ∈ R
  rw [map_inv₀]; exact hu.2.2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.CoordinateHyperplane
