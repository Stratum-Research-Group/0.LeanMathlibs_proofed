import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def adjoinInv (A : Subalgebra k K) (f : K) : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ {f⁻¹})

theorem le_localizationAt (A : Subalgebra k K) (p) : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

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

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem mul_mem_submodule_of_mem {A : Subalgebra k K} {N : Submodule A K} {c y : K} (hc : c ∈ A) (hy : y ∈ N) :
    c * y ∈ N :=
  N.smul_mem (⟨c, hc⟩ : A) hy

theorem le_adjoinInv (A : Subalgebra k K) (f : K) : A ≤ adjoinInv A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_adjoinInv (A : Subalgebra k K) (f : K) : f⁻¹ ∈ adjoinInv A f := Algebra.subset_adjoin (Or.inr rfl)

theorem adjoinInv_le {A C : Subalgebra k K} {f : K} (h : A ≤ C) (hf : f⁻¹ ∈ C) : adjoinInv A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h (Set.singleton_subset_iff.2 hf))

theorem mem_adjoinInv_iff {A : Subalgebra k K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ adjoinInv A f ↔ ∃ n : ℕ, f ^ n * x ∈ A := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · rw [Set.mem_singleton_iff.1 hx]
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact one_mem _⟩
    | algebraMap r => exact ⟨0, by simpa using A.algebraMap_mem r⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [e]
      exact add_mem (mul_mem (pow_mem hf _) hn) (mul_mem (pow_mem hf _) hm)
    | mul x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x * y) = (f ^ n * x) * (f ^ m * y) := by ring
      rw [e]
      exact mul_mem hn hm
  · rintro ⟨n, hn⟩
    have e : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]
    exact mul_mem (pow_mem (inv_mem_adjoinInv A f) _) (le_adjoinInv A f hn)

theorem spanIn_mono {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn R T ⊆ spanIn S T := by
  intro x hx
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem_submodule_of_mem (h r.2) a

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a : A} (ha : a ∈ p) :
    ¬ IsUnitIn (localizationAt A p) (a : K) := by
  rintro ⟨-, h0, hi⟩
  obtain ⟨c, s, hs, e⟩ := (mem_localizationAt_iff hp).1 hi
  apply hs
  have h1 : (c : K) = (a : K)⁻¹ * s := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hs)]
  have hsac : s = a * c := Subtype.ext (by
    show (s : K) = a * c
    rw [h1, ← mul_assoc, mul_inv_cancel₀ h0, one_mul])
  rw [hsac]
  exact p.mul_mem_right _ ha

theorem isUnitIn_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    IsUnitIn (localizationAt A p) (a : K) ↔ a ∉ p :=
  ⟨fun h ha => not_isUnitIn_localizationAt_of_mem hp ha h, fun h => isUnitIn_localizationAt_of_not_mem h⟩

theorem exists_isUnitIn_subset_adjoinInv_of_finite {A R : Subalgebra k K} {T : Set K} (hR : R ∈ spec A) (hT : T.Finite) (hTR : T ⊆ R) :
    ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ adjoinInv A f := by
  obtain ⟨p, hp, rfl⟩ := hR
  classical
  obtain ⟨F, rfl⟩ := hT.exists_finset_coe
  clear hT
  have key : ∃ f : A, f ∉ p ∧ ∀ t ∈ (F : Set K), (f : K) * t ∈ A := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp⟩
    | insert a F ha ih =>
      obtain ⟨f, hf, hF⟩ := ih (fun x hx => hTR (by simp [hx]))
      obtain ⟨b, s, hs, e⟩ :=
        (mem_localizationAt_iff hp).1 (hTR (Finset.mem_coe.2 (Finset.mem_insert_self a F)))
      refine ⟨f * s, fun h => (hp.mem_or_mem h).elim hf hs, ?_⟩
      intro t ht
      rw [Finset.coe_insert] at ht
      rcases ht with rfl | ht
      · have e2 : ((f * s : A) : K) * t = f * b := by
          rw [e]; push_cast; field_simp [coe_ne_zero_of_not_mem hs]
        rw [e2]
        exact mul_mem f.2 b.2
      · have e2 : ((f * s : A) : K) * t = s * (f * t) := by push_cast; ring
        rw [e2]
        exact mul_mem s.2 (hF t ht)
  obtain ⟨f, hf, hF⟩ := key
  exact ⟨f, f.2, isUnitIn_localizationAt_of_not_mem hf, fun t ht =>
    (mem_adjoinInv_iff f.2 (coe_ne_zero_of_not_mem hf)).2 ⟨1, by rw [pow_one]; exact hF t ht⟩⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero _ ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem exists_isUnitIn_le_adjoinInv_of_fg {A B R : Subalgebra k K} (hR : R ∈ spec A) (hB : B.FG) (hBR : B ≤ R) :
    ∃ f ∈ A, IsUnitIn R f ∧ B ≤ adjoinInv A f := by
  obtain ⟨t, rfl⟩ := hB
  obtain ⟨f, hf, hu, ht⟩ :=
    exists_isUnitIn_subset_adjoinInv_of_finite hR t.finite_toSet (fun x hx => hBR (Algebra.subset_adjoin hx))
  exact ⟨f, hf, hu, Algebra.adjoin_le ht⟩

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
