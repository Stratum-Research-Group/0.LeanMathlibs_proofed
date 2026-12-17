import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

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
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem exists_eq_div_of_not_isUnitIn {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime) {x : K} (hx : x ∈ localizationAt B p)
    (hn : ¬ IsUnitIn (localizationAt B p) x) : ∃ a b : B, a ∈ p ∧ b ∉ p ∧ x = a / b := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
  refine ⟨a, b, ?_, hb, rfl⟩
  by_contra ha
  apply hn
  refine ⟨hx, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
  rw [inv_div]
  exact (mem_localizationAt_iff hp).2 ⟨b, a, ha, rfl⟩

theorem not_isUnitIn_div_of_mem_of_not_mem {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime) {a b : B} (ha : a ∈ p)
    (hb : b ∉ p) : ¬ IsUnitIn (localizationAt B p) ((a : K) / b) := by
  rintro ⟨-, h0, hi⟩
  have ha0 : (a : K) ≠ 0 := fun h => h0 (by rw [h, zero_div])
  rw [inv_div] at hi
  obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_iff hp).1 hi
  have e' : ((b * d : B) : K) = ((a * c : B) : K) := by
    push_cast
    field_simp [coe_ne_zero_of_not_mem hd, ha0] at e
    linear_combination e
  have hbd : b * d = a * c := Subtype.ext e'
  exact (hp.mem_or_mem (hbd ▸ p.mul_mem_right c ha)).elim hb hd

theorem isUnitIn_localizationAt_of_not_mem {B : Subalgebra k K} {p : Ideal B} {b : B} (hb : b ∉ p) :
    IsUnitIn (localizationAt B p) (b : K) :=
  ⟨le_localizationAt B p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem isUnitIn_mul {T : Subalgebra k K} {x y : K} (hx : IsUnitIn T x) (hy : IsUnitIn T y) : IsUnitIn T (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (T : Subalgebra k K) : IsUnitIn T 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem not_isUnitIn_add {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime) {x y : K}
    (hx : x ∈ localizationAt B p) (hy : y ∈ localizationAt B p) (hnx : ¬ IsUnitIn (localizationAt B p) x)
    (hny : ¬ IsUnitIn (localizationAt B p) y) :
    ¬ IsUnitIn (localizationAt B p) (x + y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_div_of_not_isUnitIn hp hx hnx
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_eq_div_of_not_isUnitIn hp hy hny
  have e : (a : K) / b + c / d = ((a * d + b * c : B) : K) / ((b * d : B) : K) := by
    push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem hd)]
  rw [e]
  exact not_isUnitIn_div_of_mem_of_not_mem hp (add_mem (p.mul_mem_right d ha) (p.mul_mem_left b hc))
    (fun h => (hp.mem_or_mem h).elim hb hd)

theorem not_isUnitIn_mul {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime) {x y : K}
    (hx : x ∈ localizationAt B p) (hy : y ∈ localizationAt B p) (hny : ¬ IsUnitIn (localizationAt B p) y) :
    ¬ IsUnitIn (localizationAt B p) (x * y) := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_eq_div_of_not_isUnitIn hp hy hny
  have e : (a : K) / b * (c / d) = ((a * c : B) : K) / ((b * d : B) : K) := by
    push_cast; rw [div_mul_div_comm]
  rw [e]
  exact not_isUnitIn_div_of_mem_of_not_mem hp (p.mul_mem_left a hc) (fun h => (hp.mem_or_mem h).elim hb hd)

theorem localizationAt_mem_spec_of_le_of_le {B C : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime)
    (hBC : B ≤ C) (hCT : C ≤ localizationAt B p) : localizationAt B p ∈ spec C := by
  let P' : Ideal C :=
    { carrier := {c | ¬ IsUnitIn (localizationAt B p) (c : K)}
      add_mem' := fun {x y} hx hy => not_isUnitIn_add hp (hCT x.2) (hCT y.2) hx hy
      zero_mem' := fun h => h.2.1 rfl
      smul_mem' := fun c x hx => not_isUnitIn_mul hp (hCT c.2) (hCT x.2) hx }
  have hP' : P'.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one]
      intro h
      exact h (isUnitIn_one _)
    · intro x y hxy
      by_contra hc
      have hc' := not_or.1 hc
      exact hxy (isUnitIn_mul (not_not.1 hc'.1) (not_not.1 hc'.2))
  refine ⟨P', hP', le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact le_localizationAt C P' (hBC hx)
    · have hbC : (b : K) ∈ C := hBC b.2
      have hb' : (⟨b, hbC⟩ : C) ∉ P' := fun h => h (isUnitIn_localizationAt_of_not_mem hb)
      exact Algebra.subset_adjoin (Or.inr ⟨⟨b, hbC⟩, hb', rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨c, hc, rfl⟩)
    · exact hCT hx
    · exact (not_not.1 hc).2.2

theorem mem_of_forall_mem_localizationAt {A : Subalgebra k K} {x : K}
    (hx : ∀ Q : Ideal A, Q.IsMaximal → x ∈ localizationAt A Q) : x ∈ A := by
  let I : Ideal A :=
    { carrier := {b | (b : K) * x ∈ A}
      add_mem' := fun {a b} ha hb => by
        show ((a : K) + b) * x ∈ A
        rw [add_mul]; exact add_mem ha hb
      zero_mem' := by
        show ((0 : A) : K) * x ∈ A
        simp
      smul_mem' := fun c b hb => by
        show ((c : K) * b) * x ∈ A
        rw [mul_assoc]; exact mul_mem c.2 hb }
  by_cases hI : I = ⊤
  · have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    have h2 : ((1 : A) : K) * x ∈ A := h1
    simpa using h2
  · obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hQ.isPrime).1 (hx Q hQ)
    exfalso
    apply hb
    apply hIQ
    show (b : K) * x ∈ A
    have : (b : K) * x = a := by rw [e]; field_simp [coe_ne_zero_of_not_mem hb]
    rw [this]; exact a.2

theorem exists_eq_div_pow_of_mem_adjoinFractions {A : Subalgebra k K} {S : Set K} {g : K} (hS : S ⊆ A) (hgA : g ∈ A)
    (hg : g ≠ 0) {r : K}
    (hr : r ∈ adjoinFractions A S g) : ∃ a ∈ A, ∃ N : ℕ, r = a / g ^ N := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, hs, rfl⟩
    · exact ⟨x, hx, 0, by simp⟩
    · exact ⟨s, hS hs, 1, by simp⟩
  | algebraMap c => exact ⟨algebraMap k K c, A.algebraMap_mem c, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, m, rfl⟩ := hx
    obtain ⟨b, hb, n, rfl⟩ := hy
    refine ⟨a * g ^ n + b * g ^ m,
      add_mem (mul_mem ha (pow_mem hgA n)) (mul_mem hb (pow_mem hgA m)), m + n, ?_⟩
    rw [pow_add]
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, m, rfl⟩ := hx
    obtain ⟨b, hb, n, rfl⟩ := hy
    exact ⟨a * b, mul_mem ha hb, m + n, by rw [pow_add, div_mul_div_comm]⟩

theorem spanIn_subset_of_subset {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) : spanIn R X ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R X at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hX hy
  | zero => exact zero_mem R
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy => exact mul_mem c.2 hy

theorem le_normalization (B : Subalgebra k K) : B ≤ normalization B := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (A := K) (x := ⟨x, hx⟩))

theorem mem_spanIn_normalization_of_mem_spanIn {B : Subalgebra k K} {X : Set K} {y : K}
    (hy : y ∈ spanIn B (spanIn (normalization B) X)) : y ∈ spanIn (normalization B) X := by
  change y ∈ Submodule.span B _ at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact hz
  | zero => exact zero_mem (Submodule.span (normalization B) X)
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy =>
    exact Submodule.smul_mem (Submodule.span (normalization B) X)
      (⟨c, le_normalization B c.2⟩ : normalization B) hy

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring
