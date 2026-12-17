import LargeCharacteristic.Stage.LocalNakayama

noncomputable section

namespace LargeCharacteristic

section Flag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem flag_exists_adapted (G : ℝ → Set V)
    (hG : ∀ a b, a ≤ b → G b ⊆ Submodule.span K (G a)) (s : Finset ℝ) :
    ∃ (B : Set V) (lev : V → ℝ), LinearIndepOn K id B ∧
      (∀ v ∈ B, lev v ∈ s ∧ v ∈ G (lev v)) ∧
      ∀ a ∈ s, Submodule.span K (G a) = Submodule.span K {v | v ∈ B ∧ a ≤ lev v} := by
  classical
  refine Finset.induction_on_min s ?_ ?_
  · exact ⟨∅, fun _ => 0, linearIndepOn_empty K id, by simp, by simp⟩
  · intro a s ha ih
    obtain ⟨B, lev, hli, hB, hspan⟩ := ih
    have hsub : B ⊆ Submodule.span K (G a) := fun v hv =>
      hG a (lev v) (ha _ (hB v hv).1).le (hB v hv).2
    obtain ⟨B', hB't, hBB', hspan', hli'⟩ :=
      exists_linearIndepOn_extension hli (Set.subset_union_left : B ⊆ B ∪ G a)
    rw [Set.image_id, Set.image_id] at hspan'
    refine ⟨B', fun v => if v ∈ B then lev v else a, hli', ?_, ?_⟩
    · intro v hv
      by_cases hvB : v ∈ B
      · simp only [hvB, if_true]
        exact ⟨Finset.mem_insert_of_mem (hB v hvB).1, (hB v hvB).2⟩
      · simp only [hvB, if_false]
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        rcases hB't hv with h | h
        · exact absurd h hvB
        · exact h
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · have hset : {v | v ∈ B' ∧ c ≤ (if v ∈ B then lev v else c)} = B' := by
          ext v
          simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro _
          split_ifs with hvB
          · exact (ha _ (hB v hvB).1).le
          · exact le_rfl
        rw [hset]
        apply le_antisymm
        · exact Submodule.span_le.2 fun v hv => hspan' (Or.inr hv)
        · refine Submodule.span_le.2 fun v hv => ?_
          rcases hB't hv with h | h
          · exact hsub h
          · exact Submodule.subset_span h
      · have hset : {v | v ∈ B' ∧ c ≤ (if v ∈ B then lev v else a)} = {v | v ∈ B ∧ c ≤ lev v} := by
          ext v
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, hle⟩
            split_ifs at hle with hvB
            · exact ⟨hvB, hle⟩
            · exact absurd hle (not_le.2 (ha c hc))
          · rintro ⟨hvB, hle⟩
            exact ⟨hBB' hvB, by simp [hvB, hle]⟩
        rw [hset]
        exact hspan c hc

end Flag

section Cotangent

open IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O]

open Classical in

def cotClass (y : O) : CotangentSpace O :=
  if h : y ∈ maximalIdeal O then (maximalIdeal O).toCotangent ⟨y, h⟩ else 0

theorem cotClass_of_mem {y : O} (h : y ∈ maximalIdeal O) :
    cotClass y = (maximalIdeal O).toCotangent ⟨y, h⟩ := by
  unfold cotClass
  exact dif_pos h

theorem cotClass_add {y y' : O} (h : y ∈ maximalIdeal O) (h' : y' ∈ maximalIdeal O) :
    cotClass (y + y') = cotClass y + cotClass y' := by
  rw [cotClass_of_mem h, cotClass_of_mem h', cotClass_of_mem (add_mem h h'), ← map_add]
  rfl

theorem cotClass_mul {c y : O} (h : y ∈ maximalIdeal O) :
    cotClass (c * y) = (residue O c) • cotClass y := by
  rw [cotClass_of_mem h, cotClass_of_mem (Ideal.mul_mem_left _ c h), ← ResidueField.algebraMap_eq,
    algebraMap_smul, ← map_smul]
  rfl

theorem cotClass_eq_zero_iff {y : O} (h : y ∈ maximalIdeal O) :
    cotClass y = 0 ↔ y ∈ maximalIdeal O ^ 2 := by
  rw [cotClass_of_mem h, Ideal.toCotangent_eq_zero]

theorem cotClass_zero : cotClass (0 : O) = 0 := by
  rw [cotClass_of_mem (zero_mem _)]
  exact map_zero _

theorem cotClass_sub {y y' : O} (h : y ∈ maximalIdeal O) (h' : y' ∈ maximalIdeal O) :
    cotClass (y - y') = cotClass y - cotClass y' := by
  have := cotClass_add (sub_mem h h') h'
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem cotClass_sum {ι : Type*} (s : Finset ι) (c : ι → O) (v : ι → O)
    (hv : ∀ i ∈ s, v i ∈ maximalIdeal O) :
    cotClass (∑ i ∈ s, c i * v i) = ∑ i ∈ s, residue O (c i) • cotClass (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cotClass_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      cotClass_add (Ideal.mul_mem_left _ _ (hv a (Finset.mem_insert_self _ _)))
        (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (hv i (Finset.mem_insert_of_mem hi))),
      cotClass_mul (hv a (Finset.mem_insert_self _ _)),
      ih fun i hi => hv i (Finset.mem_insert_of_mem hi)]

theorem cotClass_mem_span_iff {T : Set O} (hT : T ⊆ maximalIdeal O) {y : O}
    (hy : y ∈ maximalIdeal O) :
    cotClass y ∈ Submodule.span (ResidueField O) (cotClass '' T) ↔
      y ∈ Ideal.span T ⊔ maximalIdeal O ^ 2 := by
  have hspanT : Ideal.span T ≤ maximalIdeal O := Ideal.span_le.2 hT
  constructor
  · intro hv
    have key : ∀ v ∈ Submodule.span (ResidueField O) (cotClass '' T), ∃ y' ∈ Ideal.span T,
        cotClass y' = v := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨t, ht, rfl⟩ := hv
        exact ⟨t, Ideal.subset_span ht, rfl⟩
      | zero => exact ⟨0, zero_mem _, cotClass_zero⟩
      | add v v' _ _ h1 h2 =>
        obtain ⟨a, ha, rfl⟩ := h1
        obtain ⟨a', ha', rfl⟩ := h2
        exact ⟨a + a', add_mem ha ha', cotClass_add (hspanT ha) (hspanT ha')⟩
      | smul c v _ h1 =>
        obtain ⟨a, ha, rfl⟩ := h1
        obtain ⟨c', rfl⟩ := residue_surjective c
        exact ⟨c' * a, Ideal.mul_mem_left _ _ ha, cotClass_mul (hspanT ha)⟩
    obtain ⟨y', hy', he⟩ := key _ hv
    have h0 : cotClass (y - y') = 0 := by
      rw [cotClass_sub hy (hspanT hy'), he, sub_self]
    rw [cotClass_eq_zero_iff (sub_mem hy (hspanT hy'))] at h0
    have : y = y' + (y - y') := by ring
    rw [this]
    exact Submodule.add_mem_sup hy' h0
  · intro hv
    have aux : ∀ t ∈ Ideal.span T,
        cotClass t ∈ Submodule.span (ResidueField O) (cotClass '' T) := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht => exact Submodule.subset_span ⟨t, ht, rfl⟩
      | zero => rw [cotClass_zero]; exact zero_mem _
      | add a a' ha ha' h1 h2 =>
        rw [cotClass_add (hspanT ha) (hspanT ha')]
        exact add_mem h1 h2
      | smul c a ha h1 =>
        rw [smul_eq_mul, cotClass_mul (hspanT ha)]
        exact Submodule.smul_mem _ _ h1
    obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.1 hv
    have hsm : s ∈ maximalIdeal O := Ideal.pow_le_self two_ne_zero hs
    rw [cotClass_add (hspanT ht) hsm, (cotClass_eq_zero_iff hsm).2 hs, add_zero]
    exact aux t ht

theorem span_eq_maximalIdeal_of_cotClass [IsNoetherianRing O] {T : Set O}
    (hT : T ⊆ maximalIdeal O)
    (hspan : Submodule.span (ResidueField O) (cotClass '' T) = ⊤) :
    Ideal.span T = maximalIdeal O := by
  refine localNakayama_span_eq_maximalIdeal T hT fun y hy => ?_
  exact (cotClass_mem_span_iff hT hy).1 (hspan ▸ Submodule.mem_top)

theorem mem_maximalIdeal_of_cotClass_linearIndependent {ι : Type*} [Fintype ι] (v : ι → O)
    (hv : ∀ i, v i ∈ maximalIdeal O)
    (hli : LinearIndependent (ResidueField O) (fun i => cotClass (v i))) (c : ι → O)
    (hc : ∑ i, c i * v i ∈ maximalIdeal O ^ 2) : ∀ i, c i ∈ maximalIdeal O := by
  have h0 : cotClass (∑ i, c i * v i) = 0 :=
    (cotClass_eq_zero_iff (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hv i))).2 hc
  rw [cotClass_sum _ _ _ fun i _ => hv i] at h0
  have := Fintype.linearIndependent_iff.1 hli (fun i => residue O (c i)) h0
  intro i
  rw [← residue_eq_zero_iff]
  exact this i

end Cotangent

end LargeCharacteristic

end
