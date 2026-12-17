import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TwistedCombination
open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.TwistedCombination
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u v

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] {S B : Set κ}

lemma exists_fixing_apply_not_mem_closure (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {x : κ}
    (hx : x ∉ (AlgebraicIndependent.matroid L κ).closure S) {T : Set κ}
    (fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) ((AlgebraicIndependent.matroid L κ).closure S),
      σ x ∉ (AlgebraicIndependent.matroid L κ).closure T := by
  obtain ⟨y, hy⟩ := exists_notMem_closure hinf (fS.union fT)
  have hy' : y ∉ (AlgebraicIndependent.matroid L κ).closure S := fun h =>
    hy ((AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_left h)
  obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_of_algebraicIndependent (ι := Unit) (x := fun _ => x) (y := fun _ => y)
    (algebraicIndependent_unique_type_iff.2 (transcendental_matroidClosureField hx))
    (algebraicIndependent_unique_type_iff.2 (transcendental_matroidClosureField hy'))
  rw [coe_matroidClosureField] at hσ
  exact ⟨σ, hσ, fun h => hy ((AlgebraicIndependent.matroid L κ).closure_subset_closure
    subset_union_right (e () ▸ h))⟩

lemma mem_closure_of_sub_mem_closure (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {x : κ}
    (h : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) ((AlgebraicIndependent.matroid L κ).closure S),
      σ x - x ∈ (AlgebraicIndependent.matroid L κ).closure S) :
    x ∈ (AlgebraicIndependent.matroid L κ).closure S := by
  by_contra hx
  obtain ⟨σ, hσ, e⟩ := exists_fixing_apply_not_mem_closure hinf fS hx
    (fS.union ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_singleton x)))
  refine e ?_
  have h1 : σ x - x ∈ matroidClosureField L (S ∪ {x}) := (coe_matroidClosureField _).superset
    ((AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_left (h σ hσ))
  have h2 : x ∈ matroidClosureField L (S ∪ {x}) := (coe_matroidClosureField _).superset
    (subset_closure_of_subset rfl subset_union_right rfl)
  simpa using (coe_matroidClosureField _).subset (add_mem h1 h2)

omit [IsAlgClosed κ] in
lemma mem_closure_of_isAlgebraic {x : κ} (h : IsAlgebraic L x) :
    x ∈ (AlgebraicIndependent.matroid L κ).closure S :=
  mem_closure_iff_isAlgebraic_adjoin.2 (h.extendScalars (algebraMap L _).injective)

omit [IsAlgClosed κ] in
lemma exists_isAlgebraicallyGenericOver (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fB : (AlgebraicIndependent.matroid L κ).IsRkFinite B) (N : ℕ) :
    ∃ α : Fin N → κ, IsAlgebraicallyGenericOver L B α := by
  induction N with
  | zero => exact ⟨Fin.elim0, by simp [IsAlgebraicallyGenericOver]⟩
  | succ N ih =>
    obtain ⟨α, h⟩ := ih
    obtain ⟨t, ht⟩ := exists_notMem_closure hinf (fB.union (isRkFinite_range_of_finite α))
    refine ⟨Fin.cons t α, ?_⟩
    rw [IsAlgebraicallyGenericOver, Fin.range_cons, union_insert,
      (AlgebraicIndependent.matroid L κ).eRk_insert_eq_add_one (by exact ⟨trivial, ht⟩), h,
      Nat.cast_succ, add_assoc]

omit [IsAlgClosed κ] in
lemma isAlgebraicallyGenericOver_empty (fB : (AlgebraicIndependent.matroid L κ).IsRkFinite B) {N : ℕ}
    {α : Fin N → κ} (h : IsAlgebraicallyGenericOver L B α) :
    IsAlgebraicallyGenericOver L ∅ α := by
  have h1 := (AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk B (range α)
  rw [h] at h1
  have h2 := eRk_range_le_card (L := L) α
  simp only [IsAlgebraicallyGenericOver, empty_union, Matroid.eRk_empty, zero_add]
  exact le_antisymm (by simpa using h2)
    ((ENat.add_le_add_iff_left fB.eRk_lt_top.ne).1 h1)

lemma genericDim_le_card_of_mem_closure {ι σ : Type*} [Finite ι] [Fintype σ]
    (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B)
    {H : Subgroup (Multiplicative (ι → κ))}
    (h : ∀ c ∈ H, ∃ y : σ → κ,
      range c.toAdd ⊆ (AlgebraicIndependent.matroid L κ).closure (B ∪ range y)) :
    genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) H ≤ Fintype.card σ := by
  refine iInf₂_le_of_le B hB (iSup₂_le fun c hc => ?_)
  obtain ⟨y, hy⟩ := h c hc
  rw [relRank_pi, tsub_le_iff_left]
  refine le_trans ((AlgebraicIndependent.matroid L κ).eRk_mono
    (union_subset hy (subset_closure_of_subset rfl subset_union_left))) ?_
  rw [Matroid.eRk_closure_eq]
  refine ((AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk _ _).trans ?_
  gcongr
  exact eRk_range_le_card y

lemma evalCharacter_mem_of_identityComponent {ι : Type*} [Fintype ι] (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B)
    {K : Subgroup (Multiplicative (ι → κ))}
    (hK : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ x ∈ K, σ • x ∈ K) {χ : ι → κ[X]}
    (hχ : ∀ i, CoeffsMem B (χ i))
    (h0 : ∀ c ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) K, evalCharacter p χ c.toAdd = 0)
    {g} (hg : g ∈ K) : evalCharacter p χ g.toAdd ∈ B := by
  rw [← coe_stabilizerInvariantField_of_isFiniteRankFlat hB]
  refine mem_stabilizerInvariantField_iff.2 fun σ hσ => ?_
  have h1 := h0 _ (smul_mul_inv_mem_identityComponent hB hK hg hσ)
  rw [toAdd_mul, toAdd_inv, ← sub_eq_add_neg, evalCharacter_sub_right, sub_eq_zero] at h1
  exact (apply_evalCharacter_of_coeffsMem p hχ (f := (σ : κ →+* κ)) (mem_fixingSubgroup_iff.1 hσ) g.toAdd).trans h1

variable {G : Type*} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N e : ℕ}

omit [IsAlgClosed κ] in
lemma map_zero_and_map_neg_of_map_add {A : Type*} [AddGroup A] {Θ : A → G} (h : ∀ s t, Θ (s + t) = Θ s * Θ t) :
    Θ 0 = 1 ∧ ∀ s, Θ (-s) = (Θ s)⁻¹ := by
  have h0 : Θ 0 = 1 := by simpa using h 0 0
  exact ⟨h0, fun s => eq_inv_of_mul_eq_one_left (by rw [← h, neg_add_cancel, h0])⟩

omit [IsAlgClosed κ] [MulDistribMulAction (κ ≃ₐ[L] κ) G] in
lemma sub_mem_closure_of_hom_eq {Θ : (Fin e → κ) → G} (h : ∀ s t, Θ (s + t) = Θ s * Θ t)
    (hk : ∀ s, Θ s = 1 → ∀ i, IsAlgebraic L (s i)) {x y} (e' : Θ x = Θ y) (i : Fin e) :
    x i - y i ∈ (AlgebraicIndependent.matroid L κ).closure S :=
  mem_closure_of_isAlgebraic (hk (x - y) (by rw [sub_eq_add_neg, h, (map_zero_and_map_neg_of_map_add h).2, e', mul_inv_cancel]) i)

lemma mem_closure_of_smul_hom_eq (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {Θ : (Fin e → κ) → G}
    (h : ∀ s t, Θ (s + t) = Θ s * Θ t) (hk : ∀ s, Θ s = 1 → ∀ i, IsAlgebraic L (s i))
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun i => σ (s i)) {z : Fin e → κ}
    (hz : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, σ • Θ z = Θ z) (i : Fin e) :
    z i ∈ (AlgebraicIndependent.matroid L κ).closure S :=
  mem_closure_of_sub_mem_closure hinf fS fun σ hσ =>
    sub_mem_closure_of_hom_eq h hk ((hΘ σ z).symm.trans (hz σ (mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_rfl)))) i

lemma exists_additive_relation_evalCharacter (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B) {Θ : (Fin e → κ) → G} {h : κ → G}
    (ha : ∀ s t, Θ (s + t) = Θ s * Θ t) (hk : ∀ s, Θ s = 1 → ∀ i, IsAlgebraic L (s i))
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun i => σ (s i))
    (ha' : ∀ s t, h (s + t) = h s * h t)
    (hh : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ s, σ • h s = h (σ s)) {χ : Fin e → κ[X]}
    (hχ : ∀ i, CoeffsMem B (χ i)) {s : κ} (hs : s ∉ B) {z : Fin e → κ} (hz : Θ z = h s) :
    ∃ a b : κ[X], CoeffsMem B a ∧ CoeffsMem B b ∧ b ≠ 0 ∧ evalAdditive p a s + evalAdditive p b (evalCharacter p χ z) ∈ B := by
  let T : Subgroup (Multiplicative (Fin 2 → κ)) :=
    { carrier := {x | ∃ z, Θ z = h (x.toAdd 0) ∧ x.toAdd 1 = evalCharacter p χ z}
      one_mem' := ⟨0, by simp [(map_zero_and_map_neg_of_map_add ha).1, (map_zero_and_map_neg_of_map_add ha').1], by simp⟩
      mul_mem' := by
        rintro x y ⟨z, h1, h2⟩ ⟨w, h3, h4⟩
        exact ⟨z + w, by simp [ha, ha', h1, h3], by simp [evalCharacter_add_right, h2, h4]⟩
      inv_mem' := by
        rintro x ⟨z, h1, h2⟩
        exact ⟨-z, by simp [(map_zero_and_map_neg_of_map_add ha).2, (map_zero_and_map_neg_of_map_add ha').2, h1], by simp [evalCharacter_neg_right, h2]⟩ }
  have hT : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ x ∈ T, σ • x ∈ T := by
    rintro σ hσ x ⟨z, h1, h2⟩
    refine ⟨fun i => σ (z i), by rw [← hΘ, h1, hh σ hσ]; rfl, ?_⟩
    rw [toAdd_smul_apply, h2]
    exact apply_evalCharacter_of_coeffsMem p hχ (f := (σ : κ →+* κ)) (mem_fixingSubgroup_iff.1 hσ) z
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  have hF := hasBoundedSupport_pi (L := L) (κ := κ) (ι := Fin 2)
  have hd : genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T) ≤ Fintype.card Unit := by
    refine genericDim_le_card_of_mem_closure hB fun c hc => ⟨fun _ => c.toAdd 0, ?_⟩
    obtain ⟨z, h1, h2⟩ := identityComponent_le T hc
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact subset_closure_of_subset rfl subset_union_right ⟨(), rfl⟩
    · have : ∀ i, z i ∈ matroidClosureField L (B ∪ range fun _ : Unit => c.toAdd 0) := fun i =>
        (coe_matroidClosureField _).superset (mem_closure_of_smul_hom_eq hinf (hB.isRkFinite.union (isRkFinite_range_of_finite _)) ha hk hΘ
          (fun σ hσ => by
            rw [h1, hh σ (mem_fixingSubgroup_of_subset hσ subset_union_left)]
            exact congrArg h (mem_fixingSubgroup_iff.1 hσ _ (Or.inr ⟨(), rfl⟩))) i)
      refine (coe_matroidClosureField _).subset ?_
      change c.toAdd 1 ∈ matroidClosureField L _
      rw [h2]
      exact sum_mem fun i _ => CoeffsMem.evalAdditive_mem p ((hχ i).mono
        ((subset_closure_of_subset rfl subset_union_left).trans (coe_matroidClosureField _).superset)) (this i)
  obtain ⟨φ, h0, h1, h2⟩ := exists_additive_relation_stabilizerInvariantField p hinf (isConnectedSubgroup_identityComponent hG hF T) (S := B)
    (fun σ hσ c hc => smul_mem_identityComponent hG hF (hT σ hσ) hc) id (hd.trans_lt (by
      rw [Fintype.card_fin, Fintype.card_unit]; exact_mod_cast one_lt_two))
  rw [coe_stabilizerInvariantField_of_isFiniteRankFlat hB] at h1
  have h3 := evalCharacter_mem_of_identityComponent p hB hT h1 h2 (g := Multiplicative.ofAdd ![s, evalCharacter p χ z]) ⟨z, hz, rfl⟩
  simp only [evalCharacter.eq_1 p φ, Fin.sum_univ_two, toAdd_ofAdd, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h3
  refine ⟨φ 0, φ 1, h1 0, h1 1, fun b0 => ?_, h3⟩
  have a0 : φ 0 ≠ 0 := fun a0 => h0 (by ext1 j; fin_cases j <;> simp [a0, b0])
  rw [b0, evalAdditive_zero_left, add_zero] at h3
  obtain ⟨σ, hσ, e'⟩ := exists_fixing_apply_not_mem_closure hinf hB.isRkFinite (by rwa [hB.closure_eq])
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite
      (finite_evalAdditive_fiber p a0 (evalAdditive p (φ 0) s)))
  rw [hB.closure_eq] at hσ
  exact e' (subset_closure_of_subset rfl subset_rfl
    (((h1 0).apply_evalAdditive p (f := (σ : κ →+* κ)) (mem_fixingSubgroup_iff.1 hσ) s).symm.trans (mem_fixingSubgroup_iff.1 hσ _ h3)))

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.TwistedCombination
