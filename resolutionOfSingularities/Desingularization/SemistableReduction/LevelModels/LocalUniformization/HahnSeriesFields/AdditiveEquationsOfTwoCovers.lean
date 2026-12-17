import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CharacterRelationsClosure
open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u v w

namespace TwistedCombination
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] {B : Set κ}
  {G : Type*} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N e : ℕ}

lemma degreesLT_of_characterDegree_lt {κ ι : Type*} [Field κ] [Fintype ι] {χ : ι → κ[X]} {d : ℕ} (h : characterDegree χ < d) :
    DegreesLT d χ := fun i _ hk => coeff_eq_zero_of_natDegree_lt
  (((Finset.le_sup (f := fun i => (χ i).natDegree) (Finset.mem_univ i)).trans_lt h).trans_le hk)

lemma characterDegree_lt_of_degreesLT {κ ι : Type*} [Field κ] [Fintype ι] {χ : ι → κ[X]} {d : ℕ} (h : DegreesLT d χ)
    (h0 : χ ≠ 0) : characterDegree χ < d := by
  cases d with
  | zero => exact (h0 (funext fun i => Polynomial.ext fun k => h i k (Nat.zero_le _))).elim
  | succ d => exact Nat.lt_succ_of_le (Finset.sup_le fun i _ => natDegree_le_of_degreesLT h i)

lemma degreesLT_of_degreesLT_of_isAdditiveCover (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B) {h : (Fin N → κ) → κ → G}
    {Θ Θ' : (Fin e → κ) → G}
    (hh : ∀ (σ : κ ≃ₐ[L] κ) α s, IsAlgebraicallyGenericOver L ∅ α → σ • h α s = h (fun i => σ (α i)) (σ s))
    (ha : ∀ α, IsAlgebraicallyGenericOver L ∅ α → ∀ s t, h α (s + t) = h α s * h α t)
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun i => σ (s i)) (f : IsAdditiveCover p L h Θ)
    (f' : IsAdditiveCover p L h Θ')
    {χ χ' : Fin e → κ[X]} (hχ : ∀ i, CoeffsMem B (χ i)) (hχ' : ∀ i, CoeffsMem B (χ' i))
    (hz : ∀ z z', Θ z = Θ' z' → evalCharacter p χ z + evalCharacter p χ' z' ∈ B) {d : ℕ} (hd : DegreesLT d χ') : DegreesLT d χ := by
  by_cases h0 : χ = 0
  · intro i k _; simp [h0]
  obtain ⟨α, hα⟩ := exists_isAlgebraicallyGenericOver hinf hB.isRkFinite N
  have hα0 := isAlgebraicallyGenericOver_empty hB.isRkFinite hα
  have fB := hB.isRkFinite.union (isRkFinite_range_of_finite α)
  obtain ⟨s, hs⟩ := exists_notMem_closure hinf fB
  have m : h α s ∈ (genericSubgroup L h : Set G) := Subgroup.subset_closure ⟨α, s, hα0, rfl⟩
  obtain ⟨z, e1⟩ := f.onto.superset m
  obtain ⟨z', e2⟩ := f'.onto.superset m
  have sB : B ⊆ (AlgebraicIndependent.matroid L κ).closure (B ∪ range α) :=
    subset_closure_of_subset rfl subset_union_left
  have hβ := sB (hz z z' (e1.trans e2.symm))
  have cl := coe_matroidClosureField (κ₀ := L) (B ∪ range α)
  have h0' : χ' ≠ 0 := by
    rintro rfl
    exact (f.characterDegree B hB χ h0 hχ α hα _ rfl s z hs e1 0 1 (cl ▸ coeffsMem_zero) (cl ▸ coeffsMem_one)
      one_ne_zero (by simpa using hβ)).1 rfl
  obtain ⟨a, b, ca, cb, b0, hab⟩ := exists_additive_relation_evalCharacter p hinf (isFiniteRankFlat_closure fB) f.add f.ker hΘ (ha α hα0)
    (fun σ hσ s => by
      rw [hh σ α s hα0]
      congr 1
      exact funext fun i => mem_fixingSubgroup_iff.1 hσ _ (subset_closure_of_subset rfl subset_union_right ⟨i, rfl⟩))
    (fun i => (hχ i).mono sB) hs e1
  have d1 := (f.characterDegree B hB χ h0 hχ α hα _ rfl s z hs e1 a b ca cb b0 hab).2
  have clB : (matroidClosureField L B : Set κ) = B := (coe_matroidClosureField B).trans hB.closure_eq
  have d2 := (f'.characterDegree B hB (-χ') (neg_ne_zero.2 h0')
    (fun i => clB ▸ CoeffsMem.neg (clB.symm ▸ hχ' i)) α hα _ rfl s z' hs e2 a b ca cb b0 (by
      have e3 : evalCharacter p (-χ') z' = evalCharacter p χ z - (evalCharacter p χ z + evalCharacter p χ' z') := by
        have := evalCharacter_add_left p (-χ') χ' z'
        rw [neg_add_cancel, evalCharacter_zero_left] at this
        linear_combination -this
      rw [e3, evalAdditive_sub_right, ← add_sub_assoc]
      rw [← cl] at cb hab hβ ⊢
      exact sub_mem hab (cb.evalAdditive_mem p hβ))).2
  have d3 : characterDegree (-χ') = characterDegree χ' := by simp [characterDegree]
  have := characterDegree_lt_of_degreesLT hd h0'
  exact degreesLT_of_characterDegree_lt (by omega)

lemma mem_span_invariant_of_degreesLT {ι : Type*} [Fintype ι] {C : Subgroup (Multiplicative (ι → κ))}
    (hC : ∀ σ : κ ≃ₐ[L] κ, ∀ c ∈ C, σ • c ∈ C) (d : ℕ) {χ : ι → κ[X]}
    (hχ : χ ∈ annihilatorCharacters p {y | Multiplicative.ofAdd y ∈ C}) (hd : DegreesLT d χ) :
    χ ∈ Submodule.span κ {φ | (φ ∈ annihilatorCharacters p {y | Multiplicative.ofAdd y ∈ C} ∧
      ∀ i, CoeffsMem (stabilizerInvariantField L (∅ : Set κ) : Set κ) (φ i)) ∧ DegreesLT d φ} := by
  let T : Submodule κ (ι → κ[X]) :=
    { carrier := {φ | DegreesLT d φ}
      zero_mem' := fun _ _ _ => by simp
      add_mem' := fun ha hb i k hk => by simp [ha i k hk, hb i k hk]
      smul_mem' := fun c _ ha i k hk => by simp [ha i k hk] }
  have e' : {y | Multiplicative.ofAdd y ∈ C} = {y | ∃ c ∈ C, y = fun j => c.toAdd (id j)} :=
    Set.ext fun y => ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨c, hc, rfl⟩; exact hc⟩
  have := (eq_span_coeffsMem_stabilizerInvariantField (L := L) ∅ (annihilatorCharacters p {y | Multiplicative.ofAdd y ∈ C} ⊓ T) fun σ hσ φ hφ =>
    ⟨e' ▸ annihilatorCharacters_map_mem_of_stable p (fun σ _ => hC σ) id σ hσ φ (e' ▸ hφ.1),
      fun i k hk => by simp [hφ.2 i k hk]⟩).le (Submodule.mem_inf.2 ⟨hχ, hd⟩)
  exact Submodule.span_mono (fun φ hφ => by exact ⟨⟨hφ.1.1, hφ.2⟩, hφ.1.2⟩) this

lemma exists_pow_coeff_mem_bot {a : κ[X]} (h : CoeffsMem (stabilizerInvariantField L (∅ : Set κ) : Set κ) a) :
    ∃ j, ∀ j', j ≤ j' → ∀ k, a.coeff k ^ p ^ j' ∈ (⊥ : IntermediateField L κ) := by
  choose j hj using fun k => (mem_stabilizerInvariantField_iff_pow_mem_adjoin p).1 (h k)
  refine ⟨a.support.sup j, fun j' h' k => ?_⟩
  by_cases hk : k ∈ a.support
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((Finset.le_sup hk).trans h')
    rw [pow_add, pow_mul]
    exact pow_mem (by simpa using hj k) _
  · rw [notMem_support_iff.1 hk, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    exact zero_mem _

end TwistedCombination

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.TwistedCombination Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

theorem existsAdditiveEquationsOfTwoCovers : ExistsAdditiveEquationsOfTwoCovers.{u, v, w} := by
  intro L κ _ _ _ _ p hp _ hinf G _ _ N e h Θ Θ' hh ha hΘ hΘ' f f' S hS
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  have hF := hasBoundedSupport_pi (L := L) (κ := κ) (ι := Fin e ⊕ Fin e)
  have sS : ∀ σ : κ ≃ₐ[L] κ, ∀ x ∈ S, σ • x ∈ S := fun σ x hx =>
    (hS _).2 ((hΘ' σ _).symm.trans ((congrArg _ ((hS x).1 hx)).trans (hΘ σ _)))
  have hC := isConnectedSubgroup_identityComponent hG hF S
  have sC : ∀ σ : κ ≃ₐ[L] κ, ∀ x ∈ identityComponent _ _ S, σ • x ∈ identityComponent _ _ S :=
    fun σ x hx => smul_mem_identityComponent hG hF (sS σ) hx
  have hd : genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (identityComponent (κ ≃ₐ[L] κ)
      (AlgebraicIndependent.matroid L κ) S) ≤ Fintype.card (Fin e) := by
    refine genericDim_le_card_of_mem_closure (isFiniteRankFlat_closure (.empty _)) fun c hc => ⟨fun i => c.toAdd (.inr i), ?_⟩
    have e1 := (hS c).1 (identityComponent_le S hc)
    rintro _ ⟨i | i, rfl⟩
    · refine mem_closure_of_smul_hom_eq hinf ((Matroid.IsRkFinite.empty _).closure.union (isRkFinite_range_of_finite _))
        f'.add f'.ker hΘ' (z := fun i => c.toAdd (.inl i)) (fun σ hσ => ?_) i
      rw [e1, hΘ]
      congr 1
      exact funext fun j => mem_fixingSubgroup_iff.1 hσ _ (Or.inr ⟨j, rfl⟩)
    · exact subset_closure_of_subset rfl subset_union_right ⟨i, rfl⟩
  have key := fun B hB χ hχ h0 g hg => evalCharacter_mem_of_identityComponent p (B := B) hB (K := S) (fun σ _ => sS σ)
    (χ := χ) hχ h0 (g := g) hg
  generalize identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S = C at hC sC hd key ⊢
  have h1 : ∀ χ ∈ annihilatorCharacters p {y | Multiplicative.ofAdd y ∈ C}, ∀ d,
      DegreesLT d (fun i => χ (Sum.inl i)) ↔ DegreesLT d fun i => χ (Sum.inr i) := by
    intro χ hχ d
    obtain ⟨B, fB, cB⟩ := exists_isRkFinite_coeffsMem (L := L) χ
    have cB' := fun i => (cB i).mono (subset_closure_of_subset (M := AlgebraicIndependent.matroid L κ) rfl subset_rfl)
    have k := fun z' z (e1 : Θ' z' = Θ z) => key _ (isFiniteRankFlat_closure fB) χ cB' (fun c hc => hχ _ hc)
      (Multiplicative.ofAdd (Sum.elim z' z)) ((hS _).2 e1)
    simp only [evalCharacter.eq_1 p χ, Fintype.sum_sum_type] at k
    exact ⟨degreesLT_of_degreesLT_of_isAdditiveCover p hinf (isFiniteRankFlat_closure fB) hh ha hΘ f f' (fun i => cB' _) (fun i => cB' _)
        fun z z' e1 => add_comm (G := κ) _ _ ▸ k z' z e1.symm,
      degreesLT_of_degreesLT_of_isAdditiveCover p hinf (isFiniteRankFlat_closure fB) hh ha hΘ' f' f (fun i => cB' _) (fun i => cB' _) k⟩
  obtain ⟨ψ, D, a, b, hψ, ua, ub, hD, hab, hz⟩ := exists_annihilator_basis_isUnit_leadingCoeff p {y | Multiplicative.ofAdd y ∈ C}
    (fun φ => ∀ i, CoeffsMem (stabilizerInvariantField L (∅ : Set κ) : Set κ) (φ i)) h1
    (fun χ hχ d hd => mem_span_invariant_of_degreesLT p sC d hχ hd) fun i => by
      obtain ⟨φ, h0, c1, h2⟩ := exists_additive_relation_stabilizerInvariantField p hinf hC (S := ∅) (fun σ _ => sC σ)
        (fun o : Option (Fin e) => o.elim (Sum.inl i) Sum.inr) (hd.trans_lt (by
          rw [Fintype.card_option]; exact_mod_cast Nat.lt_succ_self _))
      have m : Sum.elim (Pi.single i (φ none)) (fun j => φ (some j)) ∈
          annihilatorCharacters p {y | Multiplicative.ofAdd y ∈ C} := fun y hy => by
        have := h2 _ hy
        rw [evalCharacter, Fintype.sum_option] at this
        rw [evalCharacter, Fintype.sum_sum_type, ← this]
        congr 1
        exact evalCharacter_single_left p i _ fun j => y (.inl j)
      refine ⟨_, m, ?_, fun e0 => h0 ?_, fun j hj => by simp [hj]⟩
      · rintro (j | j)
        · by_cases hj : j = i
          · subst hj; simpa using c1 none
          · simpa [hj] using coeffsMem_zero
        · exact c1 _
      · have e1 : φ none = 0 := by simpa using e0
        have := (h1 _ m 0).1 (fun j k _ => by simp [e1])
        funext o
        cases o with
        | none => exact e1
        | some j => exact Polynomial.ext fun k => this j k (Nat.zero_le _)
  choose j hj using fun x : Fin e × (Fin e ⊕ Fin e) => exists_pow_coeff_mem_bot p ((hψ x.1).2 x.2)
  have hJ := fun l i => hj (l, i) (Finset.univ.sup j) (Finset.le_sup (Finset.mem_univ _))
  generalize Finset.univ.sup j = J at hJ
  refine ⟨fun l i => additivePolyComp p (monomial J 1) (ψ l i), fun l => D l + J, a, b, fun l i k => ?_, ua, ub,
    fun l i => ?_, fun l i => ?_, fun z => ?_⟩
  · rcases lt_or_ge k J with hk | hk
    · rw [coeff_additivePolyComp_monomial_of_lt p _ _ _ hk]; exact ⟨0, map_zero _⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [coeff_additivePolyComp_monomial, one_mul]
      exact IntermediateField.mem_bot.1 (hJ l i k)
  · have := natDegree_additivePolyComp_le p (monomial J 1) (ψ l i)
    have := natDegree_monomial_le (1 : κ) (m := J)
    have := hD l i
    beta_reduce
    omega
  · simp only [coeff_additivePolyComp_monomial, (hab l i).1, (hab l i).2, one_mul, pow_add, pow_mul, and_self]
  · simp only [evalCharacter_additivePolyComp, evalAdditive_monomial, one_mul, pow_eq_zero_iff (pow_ne_zero J hp.out.ne_zero)]
    exact ⟨fun h0 => connectedSubgroupEqZeroLocus L κ p hinf _ C hC z fun χ hχ =>
      hz z h0 χ fun y hy => hχ _ hy, fun hc l => (hψ l).1 z hc⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
