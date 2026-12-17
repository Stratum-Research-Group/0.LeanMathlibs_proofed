import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullGenerization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Classical
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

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
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {y : A} (hy : y ∈ q) :
    ¬ IsUnitIn (localizationAt A q) (y : K) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, c, hc, he⟩ := (mem_localizationAt_iff hq).1 hinv
  have hc0 := coe_ne_zero_of_not_mem hc
  have h1 : (y : K)⁻¹ * c = a := (eq_div_iff hc0).1 he
  have e : (c : K) = a * y := by
    calc (c : K) = (y : K) * ((y : K)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = a * y := by rw [h1, mul_comm]
  have : c = a * y := Subtype.ext (by rw [e]; rfl)
  exact hc (this ▸ q.mul_mem_left a hy)

theorem localizationAt_le_of_le {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · exact Algebra.subset_adjoin (Or.inr ⟨b, fun h' => hb (h h'), rfl⟩)

theorem exists_denominator_mem_spanIn (hB : ChartAxioms k) [FaithfulSMul k K] {A₀ R : Subalgebra k K} (hloc : IsLocalizationOf A₀ R) {z : K}
    {T : Set K} (hz : z ∈ spanIn R T) : ∃ w ∈ R, ∀ B : Subalgebra k K, A₀ ≤ B → w ∈ B → z ∈ spanIn B T := by
  obtain ⟨b, hbA, hbu, hbz⟩ := (hB.span_loc hloc).1 hz
  refine ⟨b⁻¹, hbu.2.2, fun B hAB hwB => ?_⟩
  have := mul_mem_spanIn hwB (spanIn_subset_of_le hAB _ hbz)
  rwa [← mul_assoc, inv_mul_cancel₀ hbu.2.1, one_mul] at this

theorem exists_boundaryEquation_eq_unit_mul_of_monomial_mem {π : IdealSheaf k K} {R'' : Subalgebra k K} (C'' : LogCoordinates R'' (π R'')) (hs'' : IsPositiveOrthant C'')
    (hπR'' : π R'' ⊆ R'') {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R'') (hx0 : ∀ i, x i ≠ 0) (n : Fin r → ℕ)
    (hpow : monomial x n ∈ π R'')
    (hxp : ∀ i, ¬ IsUnitIn R'' (x i) → ∀ f ∈ R'', ∀ g ∈ R'', f * g ∈ spanIn R'' {x i} →
      f ∈ spanIn R'' {x i} ∨ g ∈ spanIn R'' {x i})
    (hp'' : ∀ j : Fin C''.r, (1 : K) ∉ boundaryStratumIdeal R'' C''.boundaryEquation {j} ∧
      ∀ f ∈ R'', ∀ g ∈ R'', f * g ∈ boundaryStratumIdeal R'' C''.boundaryEquation {j} → f ∈ boundaryStratumIdeal R'' C''.boundaryEquation {j} ∨ g ∈ boundaryStratumIdeal R'' C''.boundaryEquation {j})
    (j : Fin C''.r) : ∃ i, ¬ IsUnitIn R'' (x i) ∧ ∃ u, IsUnitIn R'' u ∧ C''.boundaryEquation j = u * x i := by
  have hej : C''.boundaryEquation j ∈ R'' := boundaryEquation_mem C'' hs'' j
  have hjn := not_isUnitIn_boundaryEquation C'' hs'' j
  have hejM : C''.boundaryEquation j ∈ boundaryMonoid π R'' := by rw [← monomial_single C''.boundaryEquation j]; exact monomial_mem_boundaryMonoid C'' hs'' hπR'' _
  obtain ⟨-, N, hN⟩ := hejM.2.2 hpow
  have hprod : ∏ i, x i ^ (n i * N) ∈ spanIn R'' {C''.boundaryEquation j} := by
    have e : monomial x n ^ N = ∏ i, x i ^ (n i * N) := by
      simp only [monomial, ← Finset.prod_pow, ← pow_mul]
    rw [← e]; exact hN
  have hsing : boundaryStratumIdeal R'' C''.boundaryEquation {j} = spanIn R'' {C''.boundaryEquation j} := by unfold boundaryStratumIdeal; rw [Set.image_singleton]
  obtain ⟨i, hi⟩ := exists_mem_of_prod_pow_mem (R := R'') (by rw [← hsing]; exact (hp'' j).1)
    (by rw [← hsing]; exact (hp'' j).2) hx _ hprod
  obtain ⟨c, hc, hic⟩ := mem_spanIn_singleton_iff.1 hi
  have hin : ¬ IsUnitIn R'' (x i) := by
    intro hu
    apply hjn
    refine ⟨hej, boundaryEquation_ne_zero C'' j, ?_⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hic; exact hx0 i hic
    have e : (C''.boundaryEquation j)⁻¹ = c * (x i)⁻¹ := by
      rw [hic, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    rw [e]; exact R''.mul_mem hc hu.2.2
  refine ⟨i, hin, ?_⟩
  have hprime' := hxp i hin
  have hxi : x i ∈ spanIn R'' {x i} := subset_spanIn R'' _ rfl
  have hce : c * C''.boundaryEquation j ∈ spanIn R'' {x i} := by rw [← hic]; exact hxi
  rcases hprime' c hc (C''.boundaryEquation j) hej hce with h | h
  · obtain ⟨d, hd, rfl⟩ := mem_spanIn_singleton_iff.1 h
    exfalso; apply hjn
    have e : d * C''.boundaryEquation j = 1 := by
      have : x i * (d * C''.boundaryEquation j) = x i * 1 := by rw [mul_one]; nth_rewrite 2 [hic]; ring
      exact mul_left_cancel₀ (hx0 i) this
    refine ⟨hej, boundaryEquation_ne_zero C'' j, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left e]; exact hd
  · obtain ⟨d, hd, hde⟩ := mem_spanIn_singleton_iff.1 h
    have e : c * d = 1 := by
      have : x i * (c * d) = x i * 1 := by rw [mul_one]; nth_rewrite 2 [hic]; rw [hde]; ring
      exact mul_left_cancel₀ (hx0 i) this
    refine ⟨d, ⟨hd, right_ne_zero_of_mul_eq_one e, ?_⟩, hde⟩
    rw [← eq_inv_of_mul_eq_one_left e]; exact hc

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
