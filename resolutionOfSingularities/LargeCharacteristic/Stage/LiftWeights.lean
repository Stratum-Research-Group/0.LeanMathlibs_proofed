import LargeCharacteristic.Stage.PhaseOneGenData

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

theorem liftWeights_monomialIdeal_le {O : Type*} [CommRing O] [IsLocalRing O] {e₀ : ℕ}
    (Y : Fin e₀ → O) (hYm : ∀ j, Y j ∈ maximalIdeal O) (w : Fin e₀ → ℝ) {c : ℝ} (hc : 0 < c) :
    weightedMonomialIdeal Y w c ≤ Ideal.span (Y '' {k | c ≤ w k}) ⊔ maximalIdeal O ^ 2 := by
  classical
  unfold weightedMonomialIdeal
  rw [Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, (β i : ℝ) * w i = 0 := by simp [hcon]
    linarith
  set β' := β - Finsupp.single j 1 with hβ'
  have hβeq : β = β' + Finsupp.single j 1 := by
    ext i
    simp only [hβ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hprod1 : ∏ i, Y i ^ (Finsupp.single j 1 : Fin e₀ →₀ ℕ) i = Y j := by
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp
  have hprod : ∏ i, Y i ^ β i = (∏ i, Y i ^ β' i) * Y j := by
    conv_lhs => rw [hβeq]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hprod1]
  by_cases hβ'0 : β' = 0
  · have hb : β = Finsupp.single j 1 := by rw [hβeq, hβ'0, zero_add]
    refine Submodule.mem_sup_left (Ideal.subset_span ⟨j, ?_, ?_⟩)
    · rw [hb] at hβ
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)] at hβ
      simpa using hβ
    · rw [hb, hprod1]
  · obtain ⟨j', hj'⟩ : ∃ j', β' j' ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hβ'0 (Finsupp.ext hcon)
    have hY'm : ∏ i, Y i ^ β' i ∈ maximalIdeal O := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j')]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hYm j') _ (Nat.pos_of_ne_zero hj'))
    refine Submodule.mem_sup_right ?_
    rw [hprod, pow_two]
    exact Ideal.mul_mem_mul hY'm (hYm j)

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)

theorem liftWeights_integral (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O]
    [IsNoetherianRing O] {m₀ e₀ f₀ : ℕ} (x : Fin m₀ → O) (Y : Fin e₀ → O) (u : Fin f₀ → O)
    (w : Fin e₀ → ℚ) (hl : IsInvariantLift (I.mu O) (I.ideal O) (I.centre O) x Y u w)
    (N : ℕ) (hN : 0 < N) (hNe : Even N)
    (hconst : ∀ (i : ℤ) (a : ℝ), 0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a →
      a ≤ (2 * i + 2) / N → I.ideal O a = I.ideal O ((2 * i + 2) / N)) :
    ∀ j, ∃ nj : ℕ, (nj : ℝ) = N * (w j : ℝ) := by
  classical
  intro j
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hw0 : (0 : ℝ) < w j := by exact_mod_cast (hl.1 j).1
  have hw1 : (w j : ℝ) ≤ 1 := by exact_mod_cast (hl.1 j).2
  obtain ⟨M, hM⟩ := hNe
  have hNM : (N : ℝ) = 2 * M := by rw [hM]; push_cast; ring
  set c := ⌈(w j : ℝ) * M⌉₊ with hc
  have hcpos : 0 < c := Nat.ceil_pos.2 (mul_pos hw0 (by
    have : (0 : ℝ) < 2 * M := hNM ▸ hNr
    linarith))
  have hc1 : (c : ℝ) < (w j : ℝ) * M + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc2 : (w j : ℝ) * M ≤ c := Nat.le_ceil _
  have hcM : c ≤ M := Nat.ceil_le.2 (by
    calc (w j : ℝ) * M ≤ 1 * M := mul_le_mul_of_nonneg_right hw1 (Nat.cast_nonneg _)
      _ = M := one_mul _)
  have hi0 : (0 : ℤ) ≤ (c : ℤ) - 1 := by omega
  have hiN : 2 * ((c : ℤ) - 1) + 2 ≤ (N : ℤ) := by rw [hM]; push_cast; omega
  have hlt : 2 * (((c : ℤ) - 1 : ℤ) : ℝ) / (N : ℝ) < (w j : ℝ) := by
    rw [div_lt_iff₀ hNr, hNM]; push_cast; nlinarith
  have hle : (w j : ℝ) ≤ (2 * (((c : ℤ) - 1 : ℤ) : ℝ) + 2) / N := by
    rw [le_div_iff₀ hNr, hNM]; push_cast; nlinarith
  have heq := hconst ((c : ℤ) - 1) (w j) hi0 hiN hlt hle
  have hval : (2 * (((c : ℤ) - 1 : ℤ) : ℝ) + 2) / N = (c : ℝ) / M := by
    rw [hNM]; push_cast
    have hM0 : (M : ℝ) ≠ 0 := by
      intro h0; rw [h0] at hNM; linarith
    field_simp
    ring
  rw [hval] at heq
  by_cases hcw : (c : ℝ) / M = w j
  · refine ⟨2 * c, ?_⟩
    have hM0 : (M : ℝ) ≠ 0 := by
      intro h0; rw [h0] at hNM; linarith
    rw [← hcw, hNM]
    push_cast
    field_simp
  · exfalso
    have hgt : (w j : ℝ) < (c : ℝ) / M := lt_of_le_of_ne (by
      have hM0 : (0 : ℝ) < M := by
        have : (0 : ℝ) < 2 * M := hNM ▸ hNr
        linarith
      rw [le_div_iff₀ hM0]; exact hc2) (Ne.symm hcw)
    have hc0 : (0 : ℝ) < (c : ℝ) / M := hw0.trans hgt
    have hcle : (c : ℝ) / M ≤ 1 := by
      have hM0 : (0 : ℝ) < M := by
        have : (0 : ℝ) < 2 * M := hNM ▸ hNr
        linarith
      rw [div_le_one hM0]; exact_mod_cast hcM
    have hmspan := hl.2.1
    have hxm : ∀ i, x i ∈ maximalIdeal O := fun i => by
      rw [← hmspan]; exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
    have hYm : ∀ j, Y j ∈ maximalIdeal O := fun j => by
      rw [← hmspan]; exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))

    have hYj : Y j ∈ I.ideal O (w j) := by
      rw [hl.2.2.2.2.1 _ hw0 hw1]
      refine Submodule.mem_sup_right (Ideal.subset_span ⟨Finsupp.single j 1, ?_, ?_⟩)
      · rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
        simp
      · rw [Finset.prod_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
        simp
    rw [heq, hl.2.2.2.2.1 _ hc0 hcle] at hYj
    set S : Set (Fin e₀) := {k | (c : ℝ) / M ≤ w k}
    have hT : Set.range x ∪ Y '' S ⊆ maximalIdeal O := by
      rintro _ (⟨i, rfl⟩ | ⟨k, -, rfl⟩)
      · exact hxm i
      · exact hYm k
    have hmem : Y j ∈ Ideal.span (Set.range x ∪ Y '' S) ⊔ maximalIdeal O ^ 2 := by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hYj
      have hb' := liftWeights_monomialIdeal_le Y hYm (fun k => (w k : ℝ)) hc0 hb
      rw [← hab]
      refine add_mem (Submodule.mem_sup_left ((Ideal.span_mono Set.subset_union_left) ha)) ?_
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 hb'
      exact add_mem (Submodule.mem_sup_left ((Ideal.span_mono Set.subset_union_right) hb1))
        (Submodule.mem_sup_right hb2)
    have hcot := (cotClass_mem_span_iff hT (hYm j)).2 hmem
    have hli := lift_cotClass_linearIndependent x Y u hmspan hl.2.2.1
    set v := fun t : Fin m₀ ⊕ Fin e₀ ⊕ Fin f₀ => cotClass (Sum.elim x (Sum.elim Y u) t) with hv
    have hidx : (Sum.inr (Sum.inl j) : Fin m₀ ⊕ Fin e₀ ⊕ Fin f₀) ∉
        Set.range (Sum.inl : Fin m₀ → Fin m₀ ⊕ Fin e₀ ⊕ Fin f₀) ∪
          (fun k => (Sum.inr (Sum.inl k) : Fin m₀ ⊕ Fin e₀ ⊕ Fin f₀)) '' S := by
      rintro (⟨i, hi⟩ | ⟨k, hk, hkj⟩)
      · cases hi
      · simp only [Sum.inr.injEq, Sum.inl.injEq] at hkj
        subst hkj
        exact absurd hk (not_le.2 hgt)
    apply hli.notMem_span_image hidx
    refine (Submodule.span_mono ?_) hcot
    rintro _ ⟨_, (⟨i, rfl⟩ | ⟨k, hk, rfl⟩), rfl⟩
    · exact ⟨Sum.inl i, Or.inl ⟨i, rfl⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl k), Or.inr ⟨k, hk, rfl⟩, rfl⟩

end LargeCharacteristic

end
