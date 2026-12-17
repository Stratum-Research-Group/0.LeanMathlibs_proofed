import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalizationAtVariables
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Module.SpanRank
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

open IsLocalRing

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity

theorem mem_subring_of_approximation {B : Type*} [CommRing B] (S' : Subring B) (I : Ideal B) (N : ℕ) (hN : I ^ N = ⊥)
    (h0 : ∀ b, ∃ s ∈ S', b - s ∈ I) (h1 : ∀ a ∈ I, ∃ s ∈ S', a - s ∈ I ^ 2) (b : B) : b ∈ S' := by
  have claim : ∀ j : ℕ, ∀ z ∈ I ^ j, ∃ s ∈ S', z - s ∈ I ^ (j + 1) := by
    intro j
    induction j with
    | zero => intro z _; simpa using h0 z
    | succ j ih =>
      intro z hz
      rw [pow_succ'] at hz
      refine Submodule.mul_induction_on (C := fun z => ∃ s ∈ S', z - s ∈ I ^ (j + 1 + 1)) hz ?_ ?_
      · intro a ha w hw
        obtain ⟨s, hs, hws⟩ := ih w hw
        obtain ⟨a', ha', haa⟩ := h1 a ha
        refine ⟨a' * s, S'.mul_mem ha' hs, ?_⟩
        have hsj : s ∈ I ^ j := by
          have : s = w - (w - s) := by ring
          rw [this]; exact Ideal.sub_mem _ hw (Ideal.pow_le_pow_right (Nat.le_succ j) hws)
        have e : a * w - a' * s = a * (w - s) + (a - a') * s := by ring
        rw [e]
        refine Ideal.add_mem _ ?_ ?_
        · have := Ideal.mul_mem_mul ha hws
          rwa [← pow_succ'] at this
        · have := Ideal.mul_mem_mul haa hsj
          rwa [← pow_add, show 2 + j = j + 1 + 1 by omega] at this
      · rintro x y ⟨s, hs, hxs⟩ ⟨t, ht, hyt⟩
        refine ⟨s + t, S'.add_mem hs ht, ?_⟩
        have e : x + y - (s + t) = (x - s) + (y - t) := by ring
        rw [e]; exact Ideal.add_mem _ hxs hyt
  have claim2 : ∀ j : ℕ, ∃ s ∈ S', b - s ∈ I ^ j := by
    intro j
    induction j with
    | zero => exact ⟨0, S'.zero_mem, by simp⟩
    | succ j ih =>
      obtain ⟨s, hs, hbs⟩ := ih
      obtain ⟨t, ht, h⟩ := claim j _ hbs
      refine ⟨s + t, S'.add_mem hs ht, ?_⟩
      have e : b - (s + t) = b - s - t := by ring
      rwa [e]
  obtain ⟨s, hs, hbs⟩ := claim2 N
  rw [hN, Ideal.mem_bot, sub_eq_zero] at hbs
  rwa [hbs]

theorem le_of_le_sup_sq {R : Type*} [CommRing R] (I J : Ideal R) (N : ℕ) (hN : I ^ N = ⊥)
    (h : I ≤ J ⊔ I ^ 2) : I ≤ J := by
  have key : ∀ j : ℕ, I ≤ J ⊔ I ^ (j + 1) := by
    intro j
    induction j with
    | zero => rw [zero_add, pow_one]; exact le_sup_right
    | succ j ih =>
      have h2 : I * I ≤ J ⊔ I ^ (j + 1 + 1) := by
        calc I * I ≤ I * (J ⊔ I ^ (j + 1)) := Ideal.mul_mono_right ih
          _ = I * J ⊔ I * I ^ (j + 1) := Ideal.mul_sup _ _ _
          _ ≤ J ⊔ I ^ (j + 1 + 1) :=
            sup_le_sup (Ideal.mul_le_inf.trans inf_le_right) (le_of_eq (pow_succ' I (j + 1)).symm)
      calc I ≤ J ⊔ I ^ 2 := h
        _ = J ⊔ I * I := by rw [sq]
        _ ≤ J ⊔ (J ⊔ I ^ (j + 1 + 1)) := sup_le_sup_left h2 _
        _ = J ⊔ I ^ (j + 1 + 1) := by rw [← sup_assoc, sup_idem]
  have := key N
  rwa [pow_succ, hN, Ideal.bot_mul, sup_bot_eq] at this

variable (C : Type v) [CommRing C] [IsLocalRing C] [IsNoetherianRing C]

theorem exists_span_eq_maximalIdeal_of_spanFinrank : ∃ x : Fin (maximalIdeal C).spanFinrank → C,
    Ideal.span (Set.range x) = maximalIdeal C := by
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal C))
  let e := s.equivFin
  refine ⟨fun i => (e.symm (Fin.cast hs.symm i)).1, ?_⟩
  have hrange : Set.range (fun i => (e.symm (Fin.cast hs.symm i)).1) = (s : Set C) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm _).2
    · intro hy; exact ⟨Fin.cast hs (e ⟨y, hy⟩), by simp⟩
  show Submodule.span C _ = _
  rw [hrange]; exact hspan

theorem mem_maximalIdeal_of_sum_mul_mem_sq {n : ℕ} (hn : (maximalIdeal C).spanFinrank = n) (x : Fin n → C)
    (hx : Ideal.span (Set.range x) = maximalIdeal C)
    (a : Fin n → C) (ha : ∑ i, a i * x i ∈ maximalIdeal C ^ 2) (i : Fin n) :
    a i ∈ maximalIdeal C := by
  have hxm : ∀ i, x i ∈ maximalIdeal C := fun i => hx.le (Ideal.subset_span ⟨i, rfl⟩)
  let y : Fin n → maximalIdeal C := fun i => ⟨x i, hxm i⟩
  let v : Fin n → CotangentSpace C := fun i => (maximalIdeal C).toCotangent (y i)
  have hs : Submodule.span C (Set.range y) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal C).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    show Submodule.span C (Set.range x) = maximalIdeal C
    exact hx
  have hspan : Submodule.span (ResidueField C) (Set.range v) = ⊤ := by
    have := CotangentSpace.span_image_eq_top_iff.mpr hs
    rwa [← Set.range_comp] at this
  have hli : LinearIndependent (ResidueField C) v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
      (by rw [Fintype.card_fin, ← hn, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace])
  have hsum : ∑ j, residue C (a j) • v j = 0 := by
    have hmem : ∑ j, a j * x j ∈ maximalIdeal C :=
      (maximalIdeal C).sum_mem fun j _ => Ideal.mul_mem_left _ _ (hxm j)
    have h1 : (⟨∑ j, a j * x j, hmem⟩ : maximalIdeal C) = ∑ j, a j • y j := by
      apply Subtype.ext
      simp [y, smul_eq_mul]
    have h2 := (Ideal.toCotangent_eq_zero (maximalIdeal C) ⟨∑ j, a j * x j, hmem⟩).mpr ha
    rw [h1, map_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← ResidueField.algebraMap_eq, algebraMap_smul]
  have := linearIndependent_iff'.mp hli Finset.univ (fun j => residue C (a j)) hsum i (Finset.mem_univ _)
  exact (residue_eq_zero_iff _).mp this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity
