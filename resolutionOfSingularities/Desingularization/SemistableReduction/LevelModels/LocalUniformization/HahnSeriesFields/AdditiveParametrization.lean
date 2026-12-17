import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.DoubleAnnihilator

open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u v

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] {ι : Type*} [Fintype ι]
  {C : Subgroup (Multiplicative (ι → κ))} {S : Set κ}

lemma annihilatorCharacters_map_mem_of_stable (hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, σ • c ∈ C)
    {σ' : Type*} [Fintype σ']
    (e : σ' → ι) : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S,
      ∀ χ ∈ annihilatorCharacters p {y | ∃ c ∈ C, y = fun j => c.toAdd (e j)},
      (fun i => (χ i).map (σ : κ →+* κ)) ∈ annihilatorCharacters p {y | ∃ c ∈ C, y = fun j => c.toAdd (e j)} := by
  rintro σ hσ χ hχ _ ⟨c, hc, rfl⟩
  have h1 := evalCharacter_map p (σ : κ →+* κ) χ fun j => (σ⁻¹ • c).toAdd (e j)
  rw [hχ _ ⟨_, hS _ (inv_mem hσ) c hc, rfl⟩, map_zero] at h1
  convert h1 using 3 with j
  exact (σ.apply_symm_apply _).symm

theorem exists_additive_relation_stabilizerInvariantField (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, σ • c ∈ C) {σ' : Type*} [Fintype σ']
    (e : σ' → ι)
    (hd : genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C < Fintype.card σ') :
    ∃ χ : σ' → κ[X], χ ≠ 0 ∧
      (∀ j, CoeffsMem (stabilizerInvariantField L S : Set κ) (χ j)) ∧ ∀ c ∈ C, evalCharacter p χ (fun j => c.toAdd (e j)) = 0 := by
  obtain ⟨χ, h0, h⟩ := exists_additive_relation_of_genericDim_lt p hinf hC e hd
  obtain ⟨ψ, h1, h2, h3⟩ := exists_ne_zero_coeffsMem_stabilizerInvariantField S _ (annihilatorCharacters_map_mem_of_stable p hS e)
    ((Submodule.ne_bot_iff _).2 ⟨χ, by rintro _ ⟨c, hc, rfl⟩; exact h c hc, h0⟩)
  exact ⟨ψ, h2, h3, fun c hc => h1 _ ⟨c, hc, rfl⟩⟩

theorem exists_additive_parametrization_of_surjective_coord (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hd : genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C ≤ 1)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, σ • c ∈ C) (i₀ : ι)
    (onto : ∀ t, ∃ c ∈ C, c.toAdd i₀ = t) :
    ∃ Q : ι → κ[X], Q i₀ ≠ 0 ∧ (∀ l, CoeffsMem (stabilizerInvariantField L S : Set κ) (Q l)) ∧
      ∀ z, z ∈ C ↔ ∃ t, ∀ l, z.toAdd l = evalAdditive p (Q l) t := by
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  have hF := hasBoundedSupport_pi (L := L) (κ := κ) (ι := ι)
  have key : ∀ l, ∃ a b : κ[X], CoeffsMem (stabilizerInvariantField L S : Set κ) a ∧ CoeffsMem (stabilizerInvariantField L S : Set κ) b ∧ b ≠ 0 ∧
      (∀ c ∈ C, evalAdditive p a (c.toAdd i₀) = evalAdditive p b (c.toAdd l)) ∧ (l = i₀ → a = 1 ∧ b = 1) := by
    intro l
    by_cases hl : l = i₀
    · exact ⟨1, 1, coeffsMem_one, coeffsMem_one, one_ne_zero, by simp [hl], fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨χ, h0, h1, h2⟩ := exists_additive_relation_stabilizerInvariantField p hinf hC hS ![i₀, l] (hd.trans_lt (by
      rw [Fintype.card_fin]; exact_mod_cast one_lt_two))
    simp only [evalCharacter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    refine ⟨-χ 0, χ 1, (h1 0).neg, h1 1, fun h => h0 ?_, fun c hc => ?_, fun h => (hl h).elim⟩
    · have : χ 0 = 0 := eq_zero_of_evalAdditive_eq_zero p fun t => by
        obtain ⟨c, hc, rfl⟩ := onto t
        simpa [h] using h2 c hc
      ext1 j; fin_cases j <;> simp [this, h]
    · rw [evalAdditive_neg_left]; linear_combination -h2 c hc
  choose a b ha hb b0 hab h1 using key
  obtain ⟨u, Q, hu, hQ, u0, e⟩ := right_ore_condition_finite p (stabilizerInvariantField L S) (mem_stabilizerInvariantField_of_pow_mem p) a b ha hb b0
  have eu : Q i₀ = u := by simpa [(h1 i₀ rfl).1, (h1 i₀ rfl).2] using (e i₀).symm
  let f : Multiplicative (Unit → κ) →* Multiplicative (ι → κ) := additivePolyMatrixHom p fun l _ => Q l
  have hf : ∀ t l, (f t).toAdd l = evalAdditive p (Q l) (t.toAdd ()) := fun t l => by simp [f, evalCharacter]
  have hfs : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ x, f (σ • x) = σ • f x :=
    fun σ hσ => additivePolyMatrixHom_smul p (fun l _ => hQ l) (mem_fixingSubgroup_stabilizerInvariantField_iff.2 hσ)
  have fF : {z : Multiplicative (ι → κ) | ∀ l, evalAdditive p (b l) (z.toAdd l) = 0}.Finite :=
    Finite.pi' fun l => finite_evalAdditive_ker p (b0 l)
  have hk : ∀ c ∈ C, ∀ t, c.toAdd i₀ = (f t).toAdd i₀ →
      ∀ l, evalAdditive p (b l) (c.toAdd l) = evalAdditive p (b l) ((f t).toAdd l) := fun c hc t h l => by
    rw [← hab l c hc, h, hf, hf, eu, ← evalAdditive_additivePolyComp, e, evalAdditive_additivePolyComp]
  have e1 : C ≤ f.range := by
    refine hC.le_of_subset_mul_finite hG hF fS ?_ fF fun c hc => ?_
    · rintro σ hσ _ ⟨x, rfl⟩
      exact ⟨σ • x, hfs σ hσ x⟩
    · obtain ⟨t, ht⟩ := evalAdditive_surjective p u0 (c.toAdd i₀)
      refine ⟨f (Multiplicative.ofAdd fun _ => t), ⟨_, rfl⟩, _, fun l => ?_,
        (mul_inv_cancel_left _ c).symm⟩
      have := hk c hc (Multiplicative.ofAdd fun _ => t) (by rw [hf, eu]; exact ht.symm) l
      simp [evalAdditive_add_right, evalAdditive_neg_right, this]
  have e2 : f.range ≤ C := by
    refine (isConnectedSubgroup_range hinf fS f hfs).le_of_subset_mul_finite hG hF fS hS fF ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc, h⟩ := onto ((f t).toAdd i₀)
    refine ⟨c, hc, _, fun l => ?_, (mul_inv_cancel_left c _).symm⟩
    simp [evalAdditive_add_right, evalAdditive_neg_right, hk c hc t h l]
  refine ⟨Q, eu ▸ u0, hQ, fun z => ⟨fun hz => ?_, fun ⟨t, ht⟩ => e2
    ⟨Multiplicative.ofAdd fun _ => t, multiplicative_pi_ext fun l => by rw [hf, ht]; rfl⟩⟩⟩
  obtain ⟨t, rfl⟩ := e1 hz
  exact ⟨_, hf t⟩

theorem exists_additive_parametrization_option (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {C : Subgroup (Multiplicative (Option ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hd : genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C ≤ 1)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ C, σ • c ∈ C)
    (onto : ∀ t, ∃ c ∈ C, c.toAdd none = t) :
    ∃ (P : κ[X]) (Q : ι → κ[X]), P ≠ 0 ∧ CoeffsMem (stabilizerInvariantField L S : Set κ) P ∧
      (∀ l, CoeffsMem (stabilizerInvariantField L S : Set κ) (Q l)) ∧
      ∀ z, z ∈ C ↔ ∃ t, z.toAdd none = evalAdditive p P t ∧ ∀ l, z.toAdd (some l) = evalAdditive p (Q l) t := by
  obtain ⟨Q, h0, h1, h2⟩ := exists_additive_parametrization_of_surjective_coord p hinf hC hd fS hS none onto
  exact ⟨Q none, fun l => Q (some l), h0, h1 _, fun l => h1 _, fun z => by
    simp only [h2, Option.forall]⟩

include p in
theorem genericDim_top_eq_card (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) :
    genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (⊤ : Subgroup (Multiplicative (ι → κ))) = Fintype.card ι := by
  refine le_antisymm (genericDim_le (algebraicMatroidIsHomogeneous L κ hinf) hasBoundedSupport_pi (isConnectedSubgroup_top hinf))
    (not_lt.1 fun h => ?_)
  obtain ⟨χ, h0, h⟩ := exists_additive_relation_of_genericDim_lt_card p hinf (isConnectedSubgroup_top hinf) h
  exact h0 (eq_zero_of_evalCharacter_eq_zero p fun z => h (Multiplicative.ofAdd z) trivial)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
