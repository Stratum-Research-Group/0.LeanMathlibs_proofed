import Foliation.AllRanks.Global.Stages.CoarseIdealAssemblyInputs
import Foliation.AllRanks.Global.Stages.CoarseIdealValuationRing

noncomputable section

namespace Foliation.AllRanks.Global.Stages.CoarseIdeal

open Desingularization.LogRegularModels Compat.Torification Stages Polynomial Pointwise

universe u

section H

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_awayE (A : Subalgebra k E) (g : E) : A ≤ awayE A g :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_awayE (A : Subalgebra k E) (g : E) : g⁻¹ ∈ awayE A g :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem awayE_le_of_inv_mem {A O : Subalgebra k E} {g : E} (hA : A ≤ O) (hg : g⁻¹ ∈ O) : awayE A g ≤ O := by
  unfold awayE
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact hA hx
  · rw [Set.mem_singleton_iff.1 hx]; exact hg

theorem exists_pow_mul_mem_awayE_of_mem_awayE_mul (A : Subalgebra k E) {g h : E} (hh : h ∈ A) :
    ∀ z ∈ awayE A (g * h), ∃ t : ℕ, h ^ t * z ∈ awayE A g := by
  intro z hz
  unfold awayE at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by rw [pow_zero, one_mul]; exact le_awayE A g hx⟩
    · rw [Set.mem_singleton_iff.1 hx]
      refine ⟨1, ?_⟩
      by_cases hh0 : h = 0
      · rw [hh0, pow_one, zero_mul]; exact zero_mem _
      · rw [pow_one, mul_inv, mul_comm g⁻¹, ← mul_assoc, mul_inv_cancel₀ hh0, one_mul]
        exact inv_mem_awayE A g
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨t1, h1⟩ := hx
    obtain ⟨t2, h2⟩ := hy
    refine ⟨t1 + t2, ?_⟩
    have hhm : h ∈ awayE A g := le_awayE A g hh
    have e : h ^ (t1 + t2) * (x + y) = h ^ t2 * (h ^ t1 * x) + h ^ t1 * (h ^ t2 * y) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hhm _) h1) (mul_mem (pow_mem hhm _) h2)
  | mul x y _ _ hx hy =>
    obtain ⟨t1, h1⟩ := hx
    obtain ⟨t2, h2⟩ := hy
    refine ⟨t1 + t2, ?_⟩
    have e : h ^ (t1 + t2) * (x * y) = (h ^ t1 * x) * (h ^ t2 * y) := by ring
    rw [e]
    exact mul_mem h1 h2

theorem exists_pow_mul_mem_span_of_clear_denominators {R R' : Subalgebra k E} {h : E} (hh : h ∈ R) (hR : ∀ z ∈ R', ∃ t : ℕ, h ^ t * z ∈ R)
    (T : Set E) {z : E} (hz : z ∈ Submodule.span R' T) : ∃ t : ℕ, h ^ t * z ∈ Submodule.span R T := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨t1, h1⟩ := hx
    obtain ⟨t2, h2⟩ := hy
    refine ⟨t1 + t2, ?_⟩
    have e : h ^ (t1 + t2) * (x + y) = (⟨h ^ t2, pow_mem hh _⟩ : R) • (h ^ t1 * x) +
        (⟨h ^ t1, pow_mem hh _⟩ : R) • (h ^ t2 * y) := by
      show h ^ (t1 + t2) * (x + y) = h ^ t2 * (h ^ t1 * x) + h ^ t1 * (h ^ t2 * y)
      ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul r x _ hx =>
    obtain ⟨t1, h1⟩ := hx
    obtain ⟨t2, h2⟩ := hR r r.2
    refine ⟨t2 + t1, ?_⟩
    have e : h ^ (t2 + t1) * (r • x) = (⟨h ^ t2 * r, h2⟩ : R) • (h ^ t1 * x) := by
      show h ^ (t2 + t1) * ((r : E) * x) = h ^ t2 * (r : E) * (h ^ t1 * x)
      ring
    rw [e]
    exact Submodule.smul_mem _ _ h1

theorem exists_pow_mul_mem_icl_of_clear_denominators {R R' : Subalgebra k E} {h : E} (hh : h ∈ R) (hR : ∀ z ∈ R', ∃ t : ℕ, h ^ t * z ∈ R)
    (I : Set E) {x : E} (hx : x ∈ integralClosureIdeal R' I) : ∃ N : ℕ, h ^ N * x ∈ integralClosureIdeal R I := by
  obtain ⟨n, c, hn, hc, heq⟩ := hx
  have ht : ∀ l, ∃ t : ℕ, h ^ t * c l ∈ (Submodule.span R I) ^ l := by
    intro l
    have h1 := hc l
    rw [Submodule.span_pow] at h1 ⊢
    exact exists_pow_mul_mem_span_of_clear_denominators hh hR _ h1
  choose t ht using ht
  set M := ∑ l ∈ Finset.range (n + 1), t l with hM
  have htM : ∀ l, 1 ≤ l → l ≤ n → t l ≤ M * l := by
    intro l hl1 hln
    have h1 : t l ≤ M := Finset.single_le_sum (fun i _ => Nat.zero_le (t i)) (Finset.mem_range.2 (by omega))
    calc t l ≤ M := h1
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * l := Nat.mul_le_mul_left M hl1
  refine ⟨M, n, fun l => if 1 ≤ l ∧ l ≤ n then h ^ (M * l) * c l else 0, hn, ?_, ?_⟩
  · intro l
    show (if 1 ≤ l ∧ l ≤ n then h ^ (M * l) * c l else 0) ∈ (Submodule.span R I) ^ l
    split_ifs with hl
    · have e : h ^ (M * l) * c l = (⟨h ^ (M * l - t l), pow_mem hh _⟩ : R) • (h ^ t l * c l) := by
        show h ^ (M * l) * c l = h ^ (M * l - t l) * (h ^ t l * c l)
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (htM l hl.1 hl.2)]
      rw [e]
      exact Submodule.smul_mem _ _ (ht l)
    · exact zero_mem _
  · have e : (h ^ M * x) ^ n + ∑ i ∈ Finset.range n,
        (if 1 ≤ n - i ∧ n - i ≤ n then h ^ (M * (n - i)) * c (n - i) else 0) * (h ^ M * x) ^ i =
        h ^ (M * n) * (x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_pow, ← pow_mul]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [if_pos ⟨by omega, by omega⟩, mul_pow, ← pow_mul]
        have e2 : M * n = M * (n - i) + M * i := by rw [← mul_add, Nat.sub_add_cancel hi.le]
        rw [e2, pow_add]
        ring
    show (h ^ M * x) ^ n + ∑ i ∈ Finset.range n,
        (if 1 ≤ n - i ∧ n - i ≤ n then h ^ (M * (n - i)) * c (n - i) else 0) * (h ^ M * x) ^ i = 0
    rw [e, heq, mul_zero]

theorem exists_inv_mem_of_one_mem_spanIn {A O : Subalgebra k E} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O) (hAO : A ≤ O) {ι : Type*} (h : ι → E)
    (h1 : (1 : E) ∈ spanIn A (Set.range h)) : ∃ i, (h i)⁻¹ ∈ O := by
  by_contra H
  push Not at H
  set v := (valuationSubringOfSubalgebra O hO).valuation with hv
  have hlt : ∀ i, v (h i) < 1 := by
    intro i
    have hmem : h i ∈ O := (hO (h i)).resolve_right (H i)
    refine lt_of_le_of_ne (((valuationSubringOfSubalgebra O hO).valuation_le_one_iff _).2 hmem) (fun heq => H i ?_)
    exact ((valuationSubringOfSubalgebra O hO).valuation_le_one_iff _).1 (by rw [map_inv₀, heq, inv_one])
  have key : ∀ z ∈ Submodule.span A (Set.range h), v z < 1 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hlt i
    | zero => rw [_root_.map_zero]; exact zero_lt_one
    | add x y _ _ hx hy => exact Valuation.map_add_lt v hx hy
    | smul a x _ hx =>
      have ha : v (a : E) ≤ 1 := ((valuationSubringOfSubalgebra O hO).valuation_le_one_iff _).2 (hAO a.2)
      show v ((a : E) * x) < 1
      rw [_root_.map_mul]
      calc v (a : E) * v x ≤ 1 * v x := mul_le_mul' ha le_rfl
        _ = v x := one_mul _
        _ < 1 := hx
  have := key 1 h1
  rw [_root_.map_one] at this
  exact lt_irrefl _ this

theorem mem_of_mem_span_of_subset {R : Subalgebra k E} {X : Set E} (hX : X ⊆ R) {z : E} (hz : z ∈ Submodule.span R X) : z ∈ R := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx => exact mul_mem r.2 hx

theorem exists_ideal_eq_idealSet_of_span_subset {R : Subalgebra k E} {X : Set E} (hsub : X ⊆ R)
    (hspan : ∀ z ∈ Submodule.span R X, z ∈ X) : ∃ I' : Ideal R, X = idealSet I' := by
  refine ⟨{ carrier := {y : R | (y : E) ∈ X}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, ?_⟩
  · intro a b ha hb
    exact hspan _ (add_mem (Submodule.subset_span ha) (Submodule.subset_span hb))
  · exact hspan _ (zero_mem _)
  · intro c y hy
    exact hspan _ (Submodule.smul_mem _ c (Submodule.subset_span hy))
  · ext z
    constructor
    · intro hz
      exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy

end H

section S

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem mem_autImage_iff {σ : E ≃ₐ[K] E} {B : Subalgebra k E} {x : E} : x ∈ autImage K σ B ↔ σ.symm x ∈ B := by
  unfold autImage
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨σ.symm x, hx, by simp⟩

theorem isValuationSubalgebra_autImage {O : Subalgebra k E} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O) (σ : E ≃ₐ[K] E) : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra (autImage K σ O) := by
  intro x
  rcases hO (σ.symm x) with h | h
  · exact Or.inl ((mem_autImage_iff K).2 h)
  · refine Or.inr ((mem_autImage_iff K).2 ?_)
    rw [map_inv₀]
    exact h

theorem apply_mem_span_image_of_mem_span (σ : E ≃ₐ[K] E) {O O' : Subalgebra k E} (h : ∀ r ∈ O', σ r ∈ O) {X : Set E} {x : E}
    (hx : x ∈ Submodule.span O' X) : σ x ∈ Submodule.span O (σ '' X) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [_root_.map_add]; exact add_mem hy hz
  | smul r y _ hy =>
    show σ ((r : E) * y) ∈ _
    rw [_root_.map_mul]
    exact Submodule.smul_mem _ (⟨σ r, h _ r.2⟩ : O) hy

theorem aut_orbit_finite_of_isIntegral {x : E} (hx : IsIntegral K x) : {y : E | ∃ σ : E ≃ₐ[K] E, σ x = y}.Finite := by
  apply ((minpoly K x).rootSet_finite E).subset
  rintro _ ⟨σ, rfl⟩
  letI : Algebra K E := K.toAlgebra
  letI : Module.IsTorsionFree K E := DivisionSemiring.to_moduleIsTorsionFree
  rw [mem_rootSet_of_ne (minpoly.ne_zero hx)]
  have h1 : aeval (σ x) (minpoly K x) = σ (aeval x (minpoly K x)) := Polynomial.aeval_algHom_apply σ.toAlgHom x _
  rw [h1, minpoly.aeval, _root_.map_zero]

theorem minpoly_coeff_mem_of_isIntegral_of_isChart [IsAlgClosed E] [Algebra.IsAlgebraic K E] {A : Subalgebra k K} (hA : IsAffineChart A) {x : E}
    (hx : IsIntegral (Statement.mapToExtension K A) x) (m : ℕ) : (minpoly K x).coeff m ∈ A := by
  haveI : IsAlgClosure K E := ⟨inferInstance, inferInstance⟩
  have hxK : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hconj : ∀ σ : E ≃ₐ[K] E, IsIntegral (Statement.mapToExtension K A) (σ x) := by
    intro σ
    obtain ⟨q, hqm, hq⟩ := hx
    refine ⟨q, hqm, ?_⟩
    have h1 := Polynomial.hom_eval₂ q (algebraMap (Statement.mapToExtension K A) E) (σ : E →+* E) x
    rw [hq, _root_.map_zero] at h1
    have h2 : (σ : E →+* E).comp (algebraMap (Statement.mapToExtension K A) E) = algebraMap (Statement.mapToExtension K A) E := by
      ext c
      obtain ⟨a, -, ha⟩ := Subalgebra.mem_map.1 c.2
      show σ (c : E) = (c : E)
      rw [← ha]
      simpa using σ.commutes a
    rw [h2] at h1
    exact h1.symm
  by_cases hm : m ≤ (minpoly K x).natDegree
  · have hmon := (minpoly.monic hxK).map (algebraMap K E)
    have hdeg : ((minpoly K x).map (algebraMap K E)).natDegree = (minpoly K x).natDegree :=
      (minpoly.monic hxK).natDegree_map _
    have hcard : Multiset.card ((minpoly K x).map (algebraMap K E)).roots =
        ((minpoly K x).map (algebraMap K E)).natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits _)
    have hc : ((minpoly K x).coeff m : E) = ((minpoly K x).map (algebraMap K E)).coeff m := by
      rw [coeff_map, IntermediateField.algebraMap_apply]
    rw [coeff_eq_esymm_roots_of_card hcard (hdeg ▸ hm), hmon.leadingCoeff, one_mul] at hc
    have hroots : ∀ r ∈ ((minpoly K x).map (algebraMap K E)).roots,
        r ∈ integralClosure (Statement.mapToExtension K A) E := by
      intro r hr
      have hr' : aeval r (minpoly K x) = 0 := by
        rw [mem_roots hmon.ne_zero, IsRoot.def, eval_map_algebraMap] at hr
        exact hr
      have heq : minpoly K r = minpoly K x :=
        (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxK) hr' (minpoly.monic hxK)).symm
      obtain ⟨σ, hσr⟩ := (Normal.minpoly_eq_iff_mem_orbit E).1 heq
      subst hσr
      show σ • x ∈ _
      rw [AlgEquiv.smul_def]
      exact hconj σ
    have hes : ((minpoly K x).map (algebraMap K E)).roots.esymm
        (((minpoly K x).map (algebraMap K E)).natDegree - m) ∈ integralClosure (Statement.mapToExtension K A) E := by
      unfold Multiset.esymm
      refine Subalgebra.multiset_sum_mem _ (fun y hy => ?_)
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
      exact Subalgebra.multiset_prod_mem _ fun z hz =>
        hroots z (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hz)
    have hint : IsIntegral (Statement.mapToExtension K A) ((minpoly K x).coeff m : E) := by
      rw [hc]
      exact Subalgebra.mul_mem _ (pow_mem (neg_mem (one_mem _)) _) hes

    obtain ⟨q, hqm, hq⟩ := hint
    let e0 : A ≃ₐ[k] Statement.mapToExtension K A := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
    let eR : Statement.mapToExtension K A →+* A := e0.symm.toRingEquiv.toRingHom
    have he : ∀ c : Statement.mapToExtension K A, (((eR c : A) : K) : E) = (c : E) := by
      intro c
      have h3 := congrArg Subtype.val (e0.apply_symm_apply c)
      rw [← h3]
      rfl
    refine hA.2.2 _ ⟨q.map eR, hqm.map _, ?_⟩
    apply Subtype.val_injective
    rw [Polynomial.eval₂_map]
    have h4 := Polynomial.hom_eval₂ q ((algebraMap A K).comp eR) (K.val : K →+* E) ((minpoly K x).coeff m)
    have h5 : ((K.val : K →+* E).comp ((algebraMap A K).comp eR)) =
        algebraMap (Statement.mapToExtension K A) E := by
      ext c
      exact he c
    rw [h5] at h4
    have h6 : (K.val : K →+* E) ((minpoly K x).coeff m) = ((minpoly K x).coeff m : E) := rfl
    rw [h6, hq] at h4
    have h7 : ((eval₂ ((algebraMap A K).comp eR) ((minpoly K x).coeff m) q : K) : E) = 0 := h4
    rw [h7]
    rfl
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hm)]
    exact zero_mem _

end S

end Foliation.AllRanks.Global.Stages.CoarseIdeal

end
