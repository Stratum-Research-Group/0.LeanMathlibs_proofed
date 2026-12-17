import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.PolynomialLineKernel
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup
universe u v

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [Fact p.Prime] [CharP κ p]

variable {G : Type*} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {e : ℕ}

lemma IsAdditive.map_neg {A : Type*} [AddGroup A] {f : A → G} (h : IsAdditive f) (a : A) : f (-a) = (f a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h, neg_add_cancel, h.map_zero])

lemma isPolynomialParametrization_map (σ : κ ≃ₐ[L] κ) {f f' : κ → G} {Θ Θ' : (Fin e → κ) → G}
    (hf : ∀ s, σ • f s = f' (σ s))
    (hΘ : ∀ z, σ • Θ z = Θ' fun i => σ (z i)) {P : κ[X]} {Q : Fin e → κ[X]} (h : IsPolynomialParametrization p f Θ P Q) :
    IsPolynomialParametrization p f' Θ' (P.map (σ : κ →+* κ)) (fun l => (Q l).map (σ : κ →+* κ)) := by
  refine ⟨(Polynomial.map_ne_zero_iff σ.injective).2 h.1, fun t => ?_⟩
  obtain ⟨t₀, rfl⟩ := σ.surjective t
  have e1 := evalAdditive_map p (σ : κ →+* κ) P t₀
  simp only [RingHom.coe_coe] at e1
  rw [e1, ← hf, h.2, hΘ]
  congr 1
  funext l
  have h2 := evalAdditive_map p (σ : κ →+* κ) (Q l) t₀
  simp only [RingHom.coe_coe] at h2
  exact h2.symm

variable (p) in
theorem exists_isPolynomialParametrization_coeffsMem (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {Θ : (Fin e → κ) → G} (hadd : IsAdditive Θ)
    {S : Set κ} (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hΘ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ z, σ • Θ z = Θ fun i => σ (z i))
    (hk : ∀ z, Θ z = 1 → ∀ i, z i ∈ (AlgebraicIndependent.matroid L κ).closure S)
    {f : κ → G} (hf : IsAdditive f)
    (hfσ : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ s, σ • f s = f (σ s))
    (hr : ∀ s, ∃ z, Θ z = f s) :
    ∃ P Q, IsPolynomialParametrization p f Θ P Q ∧ CoeffsMem (stabilizerInvariantField L S : Set κ) P ∧ ∀ l, CoeffsMem (stabilizerInvariantField L S : Set κ) (Q l) := by
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  let T : Subgroup (Multiplicative (Option (Fin e) → κ)) :=
    { carrier := {c | f (c.toAdd none) = Θ fun l => c.toAdd (some l)}
      mul_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, toAdd_mul, Pi.add_apply] at ha hb ⊢
        rw [hf, ha, hb, ← hadd]; rfl
      one_mem' := by
        simp only [mem_ofPred_eq, toAdd_one, Pi.zero_apply]
        rw [hf.map_zero]; exact hadd.map_zero.symm
      inv_mem' := fun {a} ha => by
        simp only [mem_ofPred_eq, toAdd_inv, Pi.neg_apply] at ha ⊢
        rw [hf.map_neg, ha, ← hadd.map_neg]; rfl }
  have hT : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ c ∈ T, σ • c ∈ T := by
    intro σ hσ c hc
    change f (σ (c.toAdd none)) = Θ fun l => σ (c.toAdd (some l))
    rw [← hfσ σ hσ, ← hΘ σ hσ]
    exact congrArg (σ • ·) hc
  set B := (AlgebraicIndependent.matroid L κ).closure S
  have hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B := isFiniteRankFlat_closure fS
  have hFixingStable : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ c ∈ T, σ • c ∈ T := fun σ hσ =>
    hT σ (mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_rfl))
  have hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T) := isConnectedSubgroup_identityComponent hG hasBoundedSupport_pi T
  have hd : genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T) ≤ 1 := by
    have := TwistedCombination.genericDim_le_card_of_mem_closure (σ := Fin 1) hB
      (H := identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T) fun c hc => by
      refine ⟨![c.toAdd none], ?_⟩
      have hcT : c ∈ T := identityComponent_le T hc
      set D := B ∪ range ![c.toAdd none]
      have hDRkFinite : (AlgebraicIndependent.matroid L κ).IsRkFinite D := hB.isRkFinite.union (isRkFinite_range_of_finite _)
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact subset_closure_of_subset rfl subset_union_right ⟨0, rfl⟩
      | some l =>
        refine TwistedCombination.mem_closure_of_sub_mem_closure hinf hDRkFinite fun σ hσ => ?_
        have hσS : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S :=
          mem_fixingSubgroup_of_subset hσ ((subset_closure_of_subset rfl subset_rfl : S ⊆ B).trans (subset_closure_of_subset rfl subset_union_left))
        have hs : σ (c.toAdd none) = c.toAdd none :=
          mem_fixingSubgroup_iff.1 hσ _ (subset_closure_of_subset rfl subset_union_right ⟨0, rfl⟩)
        have e1 : Θ (fun l => σ (c.toAdd (some l))) = Θ fun l => c.toAdd (some l) := by
          rw [← hΘ σ hσS, ← hcT, hfσ σ hσS, hs]
        have h3 := hk _ (hadd.map_sub_eq_one_of_eq e1) l
        exact subset_closure_of_subset rfl subset_union_left h3
    simpa using this
  have onto : ∀ t, ∃ c ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T,
      c.toAdd none = t := by
    intro t
    have fS' : (AlgebraicIndependent.matroid L κ).IsRkFinite (B ∪ {t}) :=
      hB.isRkFinite.union ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_singleton t))
    obtain ⟨s, hs⟩ := exists_notMem_closure hinf fS'
    obtain ⟨z, hz⟩ := hr s
    let c : Multiplicative (Option (Fin e) → κ) := Multiplicative.ofAdd fun o => o.elim s z
    have hc : c ∈ T := by
      change f s = Θ z
      exact hz.symm
    obtain ⟨σ, hσ, hσs⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_transcendental (L := L) (transcendental_matroidClosureField hs)
      (mem_matroidClosureField_iff.2 (subset_closure_of_subset rfl subset_union_right rfl))
    rw [coe_matroidClosureField] at hσ
    have hσB : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B := mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_union_left)
    refine ⟨σ • c * c⁻¹, smul_mul_inv_mem_identityComponent hB hFixingStable hc hσB, ?_⟩
    simp [c, hσs]
  have hS : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S,
      ∀ c ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T,
      σ • c ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T :=
    fun σ hσ c hc => smul_mem_identityComponent hG hasBoundedSupport_pi (hT σ hσ) hc
  obtain ⟨P, Q, P0, hP, hQ, hPQ⟩ := exists_additive_parametrization_option p hinf hC hd fS hS onto
  refine ⟨P, Q, ⟨P0, fun t => ?_⟩, hP, hQ⟩
  have h4 := identityComponent_le T ((hPQ (Multiplicative.ofAdd fun o => o.elim (evalAdditive p P t)
    fun l => evalAdditive p (Q l) t)).2 ⟨t, rfl, fun l => rfl⟩)
  exact h4

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
