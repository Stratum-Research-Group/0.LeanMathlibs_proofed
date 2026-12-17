import Mathlib

noncomputable section

namespace Foliation.AllRanks.Global.Stages.CoarseIdeal

open Polynomial

universe u

section Val

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def valuationSubringOfSubalgebra (O : Subalgebra k E) (hO : ∀ x : E, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring E :=
  { O.toSubring with mem_or_inv_mem' := hO }

theorem mem_valuationSubringOfSubalgebra {O : Subalgebra k E} (hO : ∀ x : E, x ∈ O ∨ x⁻¹ ∈ O) {x : E} : x ∈ valuationSubringOfSubalgebra O hO ↔ x ∈ O := Iff.rfl

theorem mem_span_singleton_of_valuation_le {O : Subalgebra k E} (hO : ∀ x : E, x ∈ O ∨ x⁻¹ ∈ O) {x c : E}
    (h : (valuationSubringOfSubalgebra O hO).valuation x ≤ (valuationSubringOfSubalgebra O hO).valuation c) : x ∈ Submodule.span O {c} := by
  by_cases hc : c = 0
  · subst hc
    rw [_root_.map_zero] at h
    have hx : x = 0 := (Valuation.zero_iff _).1 (le_antisymm h zero_le)
    subst hx
    exact Submodule.zero_mem _
  · have hv : (valuationSubringOfSubalgebra O hO).valuation (x / c) ≤ 1 := by
      calc (valuationSubringOfSubalgebra O hO).valuation (x / c) = (valuationSubringOfSubalgebra O hO).valuation x * ((valuationSubringOfSubalgebra O hO).valuation c)⁻¹ := by
            rw [div_eq_mul_inv, _root_.map_mul, map_inv₀]
        _ ≤ (valuationSubringOfSubalgebra O hO).valuation c * ((valuationSubringOfSubalgebra O hO).valuation c)⁻¹ := mul_le_mul' h le_rfl
        _ = 1 := mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hc)
    have hmem : x / c ∈ O := (mem_valuationSubringOfSubalgebra hO).1 (((valuationSubringOfSubalgebra O hO).valuation_le_one_iff _).1 hv)
    refine Submodule.mem_span_singleton.2 ⟨⟨x / c, hmem⟩, ?_⟩
    rw [Subalgebra.smul_def]
    show x / c * c = x
    rw [div_mul_cancel₀ x hc]

theorem exists_pow_mem_span_singleton_of_monic_root {O : Subalgebra k E} (hO : ∀ x : E, x ∈ O ∨ x⁻¹ ∈ O) (p : E[X]) (hp : p.Monic)
    {g : E} (hg : g ≠ 0) (hroot : p.eval g = 0) (hn : 0 < p.natDegree) :
    ∃ i, 1 ≤ i ∧ i ≤ p.natDegree ∧ g ^ i ∈ Submodule.span O {p.coeff (p.natDegree - i)} := by
  by_contra H
  push Not at H
  set v := (valuationSubringOfSubalgebra O hO).valuation with hvdef
  set n := p.natDegree with hndef
  have hlt : ∀ j ∈ Finset.range n, v (p.coeff j * g ^ j) < v (g ^ n) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hi1 : 1 ≤ n - j := by omega
    have hin : n - j ≤ n := Nat.sub_le _ _
    have h1 := H (n - j) hi1 hin
    rw [Nat.sub_sub_self hj.le] at h1
    have h2 : v (p.coeff j) < v (g ^ (n - j)) := by
      by_contra h3
      exact h1 (mem_span_singleton_of_valuation_le hO (not_lt.1 h3))
    have hgj : v (g ^ j) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hg)
    have h4 : v (p.coeff j) * v (g ^ j) < v (g ^ (n - j)) * v (g ^ j) :=
      lt_of_le_of_ne (mul_le_mul' h2.le le_rfl) (fun heq => h2.ne (mul_right_cancel₀ hgj heq))
    calc v (p.coeff j * g ^ j) = v (p.coeff j) * v (g ^ j) := _root_.map_mul _ _ _
      _ < v (g ^ (n - j)) * v (g ^ j) := h4
      _ = v (g ^ n) := by rw [← _root_.map_mul, ← pow_add, Nat.sub_add_cancel hj.le]
  have hsum : ∑ j ∈ Finset.range n, p.coeff j * g ^ j = - g ^ n := by
    have he := hroot
    rw [eval_eq_sum_range, Finset.sum_range_succ, ← hndef, hp.coeff_natDegree, one_mul] at he
    linear_combination he
  have hgn : v (g ^ n) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hg)
  have := Valuation.map_sum_lt v hgn hlt
  rw [hsum, Valuation.map_neg] at this
  exact lt_irrefl _ this

theorem exists_mem_span_eq_span_singleton {O : Subalgebra k E} (hO : ∀ x : E, x ∈ O ∨ x⁻¹ ∈ O) (J : Set E) (hJ : J.Finite)
    (hne : J.Nonempty) : ∃ g ∈ J, Submodule.span O J = Submodule.span O {g} := by
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image hJ.toFinset (valuationSubringOfSubalgebra O hO).valuation (hJ.toFinset_nonempty.2 hne)
  rw [Set.Finite.mem_toFinset] at hg
  refine ⟨g, hg, le_antisymm (Submodule.span_le.2 fun f hf => ?_) (Submodule.span_mono (Set.singleton_subset_iff.2 hg))⟩
  exact mem_span_singleton_of_valuation_le hO (hmax f ((Set.Finite.mem_toFinset hJ).2 hf))

end Val

section Pow

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem multiset_prod_mem_pow {O : Subalgebra k E} (M : Submodule O E) (t : Multiset E) (ht : ∀ x ∈ t, x ∈ M) :
    t.prod ∈ M ^ Multiset.card t := by
  induction t using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Multiset.card_zero, pow_zero]
    exact Submodule.one_le.1 le_rfl
  | cons a t ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact Submodule.mul_mem_mul (ht a (Multiset.mem_cons_self _ _))
      (ih fun x hx => ht x (Multiset.mem_cons_of_mem hx))

theorem esymm_mem_pow {O : Subalgebra k E} (M : Submodule O E) (s : Multiset E) (hs : ∀ x ∈ s, x ∈ M) (i : ℕ) :
    s.esymm i ∈ M ^ i := by
  unfold Multiset.esymm
  refine Multiset.sum_induction (· ∈ M ^ i) _ (fun a b ha hb => add_mem ha hb) (zero_mem _) ?_
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hts, htc⟩ := Multiset.mem_powersetCard.1 ht
  rw [← htc]
  exact multiset_prod_mem_pow M t fun y hy => hs y (Multiset.mem_of_le hts hy)

theorem coeff_mem_pow_of_roots_mem {O : Subalgebra k E} (M : Submodule O E) (p : E[X]) (hp : p.Monic)
    (hsplit : Multiset.card p.roots = p.natDegree) (hr : ∀ x ∈ p.roots, x ∈ M) {i : ℕ} (hi : i ≤ p.natDegree) :
    p.coeff (p.natDegree - i) ∈ M ^ i := by
  rw [coeff_eq_esymm_roots_of_card hsplit (Nat.sub_le _ _), hp.leadingCoeff, one_mul, Nat.sub_sub_self hi]
  rcases neg_one_pow_eq_or E i with h | h <;> rw [h]
  · rw [one_mul]; exact esymm_mem_pow M _ hr i
  · rw [neg_one_mul]; exact neg_mem (esymm_mem_pow M _ hr i)

end Pow

section Main

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem root_minpoly_mem_of_autStable [Normal K E] {J : Set E} (hσ : ∀ σ : E ≃ₐ[K] E, ∀ f ∈ J, σ f ∈ J) {f : E} (hf : f ∈ J)
    (hint : IsIntegral K f) {r : E} (hr : r ∈ ((minpoly K f).map (algebraMap K E)).roots) : r ∈ J := by
  have hr' : aeval r (minpoly K f) = 0 := by
    rw [mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot.def, eval_map_algebraMap] at hr
    exact hr
  have heq : minpoly K r = minpoly K f :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr' (minpoly.monic hint)).symm
  obtain ⟨σ, hσr⟩ := (Normal.minpoly_eq_iff_mem_orbit E).1 heq
  subst hσr
  show σ • f ∈ J
  rw [AlgEquiv.smul_def]
  exact hσ σ f hf

def coarseGenerators (J : Set E) (N : ℕ) : Set K :=
  {x | ∃ f ∈ J, ∃ i, 1 ≤ i ∧ i ≤ (minpoly K f).natDegree ∧
    x = (minpoly K f).coeff ((minpoly K f).natDegree - i) ^ (N / i)}

theorem span_coarseGenerators_eq_pow [IsAlgClosed E] [Algebra.IsAlgebraic K E] (O : Subalgebra k E)
    (hO : ∀ x : E, x ∈ O ∨ x⁻¹ ∈ O) (J : Set E) (hJ : J.Finite) (hσ : ∀ σ : E ≃ₐ[K] E, ∀ f ∈ J, σ f ∈ J)
    (d : ℕ) (hd : ∀ f ∈ J, (minpoly K f).natDegree ≤ d) :
    Submodule.span O ((fun x : K => (x : E)) '' coarseGenerators K J d.factorial) = Submodule.span O J ^ d.factorial := by
  haveI : IsAlgClosure K E := ⟨inferInstance, inferInstance⟩
  have hint : ∀ f : E, IsIntegral K f := fun f => (Algebra.IsAlgebraic.isAlgebraic f).isIntegral
  have hmon : ∀ f : E, ((minpoly K f).map (algebraMap K E)).Monic := fun f => (minpoly.monic (hint f)).map _
  have hdeg : ∀ f : E, ((minpoly K f).map (algebraMap K E)).natDegree = (minpoly K f).natDegree :=
    fun f => (minpoly.monic (hint f)).natDegree_map _
  have hcard : ∀ f : E, Multiset.card ((minpoly K f).map (algebraMap K E)).roots =
      ((minpoly K f).map (algebraMap K E)).natDegree :=
    fun f => splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hcoeff : ∀ f : E, ∀ m, ((minpoly K f).map (algebraMap K E)).coeff m = ((minpoly K f).coeff m : E) :=
    fun f m => by rw [coeff_map, IntermediateField.algebraMap_apply]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, ⟨f, hf, i, hi1, hin, rfl⟩, rfl⟩
    have hdvd : i ∣ d.factorial := Nat.dvd_factorial hi1 (hin.trans (hd f hf))
    have h1 : ((minpoly K f).coeff ((minpoly K f).natDegree - i) : E) ∈ Submodule.span O J ^ i := by
      rw [← hcoeff, ← hdeg f]
      exact coeff_mem_pow_of_roots_mem _ _ (hmon f) (hcard f)
        (fun r hr => Submodule.subset_span (root_minpoly_mem_of_autStable K hσ hf (hint f) hr)) (by rw [hdeg]; exact hin)
    have h2 := Submodule.pow_mem_pow _ h1 (d.factorial / i)
    rw [← pow_mul, Nat.mul_div_cancel' hdvd] at h2
    push_cast
    exact h2
  · rcases J.eq_empty_or_nonempty with h0 | hne
    · subst h0
      rw [Submodule.span_empty, ← Submodule.zero_eq_bot, zero_pow (Nat.factorial_ne_zero d)]
      exact bot_le
    obtain ⟨g, hg, hspan⟩ := exists_mem_span_eq_span_singleton hO J hJ hne
    rw [hspan, Submodule.span_pow, Set.singleton_pow, Submodule.span_le, Set.singleton_subset_iff]
    by_cases hg0 : g = 0
    · rw [hg0, zero_pow (Nat.factorial_ne_zero d)]
      exact Submodule.zero_mem _
    have hroot : ((minpoly K g).map (algebraMap K E)).eval g = 0 := by
      rw [eval_map_algebraMap]; exact minpoly.aeval K g
    have hpos : 0 < ((minpoly K g).map (algebraMap K E)).natDegree := by
      rw [hdeg]; exact minpoly.natDegree_pos (hint g)
    obtain ⟨i, hi1, hin, hgi⟩ := exists_pow_mem_span_singleton_of_monic_root hO _ (hmon g) hg0 hroot hpos
    rw [hdeg, hcoeff] at hgi
    rw [hdeg] at hin
    have hdvd : i ∣ d.factorial := Nat.dvd_factorial hi1 (hin.trans (hd g hg))
    obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.1 hgi
    have hgd : g ^ d.factorial = o ^ (d.factorial / i) •
        ((minpoly K g).coeff ((minpoly K g).natDegree - i) : E) ^ (d.factorial / i) := by
      rw [← _root_.smul_pow, ho, ← pow_mul, Nat.mul_div_cancel' hdvd]
    rw [SetLike.mem_coe, hgd]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨g, hg, i, hi1, hin, rfl⟩, by simp⟩)

end Main

end Foliation.AllRanks.Global.Stages.CoarseIdeal

end
