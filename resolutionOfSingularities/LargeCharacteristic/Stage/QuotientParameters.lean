import Mathlib

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] {e : ℕ}

theorem quotientParameters_le_maximalIdeal (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (a : Fin e → ℕ) :
    Ideal.span (t '' {i | 0 < a i}) ≤ maximalIdeal O := by
  rw [← ht]
  exact Ideal.span_mono (Set.image_subset_range _ _)

theorem quotientParameters_isLocalRing (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (a : Fin e → ℕ) :
    IsLocalRing (O ⧸ Ideal.span (t '' {i | 0 < a i})) := by
  have hI : Ideal.span (t '' {i | 0 < a i}) ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal O).ne_top (top_le_iff.1
      (h ▸ quotientParameters_le_maximalIdeal t ht a))
  have : Nontrivial (O ⧸ Ideal.span (t '' {i | 0 < a i})) := Ideal.Quotient.nontrivial_iff.2 hI
  exact .of_surjective' _ Ideal.Quotient.mk_surjective

theorem quotientParameters_map_maximalIdeal (I : Ideal O) [IsLocalRing (O ⧸ I)] :
    (maximalIdeal O).map (Ideal.Quotient.mk I) = maximalIdeal (O ⧸ I) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨z, hz⟩ := hu.exists_right_inv
    obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hz
    have h1 : y * z' - 1 ∈ maximalIdeal O := by
      by_contra hc
      have hIm : I ≤ maximalIdeal O := by
        intro x hx
        by_contra hx'
        have hux : IsUnit x := by
          by_contra h'
          exact hx' ((mem_maximalIdeal _).2 h')
        have h2 : IsUnit (Ideal.Quotient.mk I x) := hux.map _
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hx] at h2
        exact not_isUnit_zero h2
      exact hc (hIm hz)
    have h3 : (1 : O) ∈ maximalIdeal O := by
      have := sub_mem (Ideal.mul_mem_right z' _ hy) h1
      simp at this
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h3)
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ maximalIdeal O := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      exact fun hu => hx (hu.map _)
    exact Ideal.mem_map_of_mem _ hy

theorem quotientParameters_span (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (a : Fin e → ℕ)
    [IsLocalRing (O ⧸ Ideal.span (t '' {i | 0 < a i}))] :
    Ideal.span (Set.range fun m : Fin (Fintype.card {i // a i = 0}) =>
      Ideal.Quotient.mk (Ideal.span (t '' {i | 0 < a i}))
        (t ((Fintype.equivFin {i // a i = 0}).symm m))) =
      maximalIdeal (O ⧸ Ideal.span (t '' {i | 0 < a i})) := by
  rw [← quotientParameters_map_maximalIdeal, ← ht, Ideal.map_span]
  apply le_antisymm
  · refine Ideal.span_mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    by_cases hi : a i = 0
    · refine Ideal.subset_span ⟨Fintype.equivFin {i // a i = 0} ⟨i, hi⟩, ?_⟩
      simp
    · have h0 : Ideal.Quotient.mk (Ideal.span (t '' {i | 0 < a i})) (t i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, Nat.pos_of_ne_zero hi, rfl⟩)
      rw [SetLike.mem_coe, h0]
      exact zero_mem _

theorem quotientParameters_dim [IsNoetherianRing O] (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O)
    (hdim : ringKrullDim O = ((e : ℕ∞) : WithBot ℕ∞)) (a : Fin e → ℕ) :
    ((Fintype.card {i // a i = 0} : ℕ∞) : WithBot ℕ∞) ≤
      ringKrullDim (O ⧸ Ideal.span (t '' {i | 0 < a i})) := by
  classical
  have hlocal := quotientParameters_isLocalRing t ht a
  have hs : t '' {i | 0 < a i} ⊆ Ring.jacobson O := by
    have hJ : maximalIdeal O ≤ Ring.jacobson O := by
      rw [← Ideal.jacobson_bot]
      exact IsLocalRing.maximalIdeal_le_jacobson ⊥
    intro x hx
    refine hJ ?_
    exact quotientParameters_le_maximalIdeal t ht a (Ideal.subset_span hx)
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_encard _ hs
  rw [hdim] at h1
  have henc : (t '' {i | 0 < a i}).encard ≤ (Fintype.card {i // 0 < a i} : ℕ∞) := by
    refine (Set.encard_image_le t _).trans (le_of_eq ?_)
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
    rfl
  have hcard : Fintype.card {i // a i = 0} + Fintype.card {i // 0 < a i} = e := by
    have h := Fintype.card_congr ((Equiv.sumCongr (Equiv.refl {i // a i = 0})
      (Equiv.subtypeEquivRight fun i => Nat.pos_iff_ne_zero)).trans (Equiv.sumCompl _))
    rwa [Fintype.card_sum, Fintype.card_fin] at h
  have hnb : ringKrullDim (O ⧸ Ideal.span (t '' {i | 0 < a i})) ≠ ⊥ := by
    have : Nontrivial (O ⧸ Ideal.span (t '' {i | 0 < a i})) := inferInstance
    exact ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) ringKrullDim_nonneg_of_nontrivial)
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 hnb
  rw [← hd] at h1 ⊢
  have h2 : (e : ℕ∞) ≤ d + (Fintype.card {i // 0 < a i} : ℕ∞) := by
    have h3 : ((e : ℕ∞) : WithBot ℕ∞) ≤ ((d + (t '' {i | 0 < a i}).encard : ℕ∞) : WithBot ℕ∞) := by
      rw [WithBot.coe_add]
      exact h1
    exact (WithBot.coe_le_coe.1 h3).trans (add_le_add_right henc _ |>.trans_eq (by rfl))
  have h4 : ((Fintype.card {i // a i = 0} : ℕ) : ℕ∞) + (Fintype.card {i // 0 < a i} : ℕ∞) ≤
      d + (Fintype.card {i // 0 < a i} : ℕ∞) := by
    rw [← Nat.cast_add, hcard]
    exact h2
  exact WithBot.coe_le_coe.2 ((ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 h4)

end LargeCharacteristic

end
