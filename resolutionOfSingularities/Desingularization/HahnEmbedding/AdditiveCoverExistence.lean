import Desingularization.HahnEmbedding.SpecializedParametrization
open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
open Desingularization.AbsorbingWords.AdditivePolynomialParametrization Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

theorem existsAdditiveCover : ExistsAdditiveCover.{u, v, w} := by
  intro k L κ _ _ _ _ _ _ _ p _ _ hinf G _ _ n hF N h u hu0 heqv hgen hspec
  have H : GenericAdditiveFamily h u := ⟨hu0, heqv, hgen, hspec⟩
  have hG := algebraicMatroidGeometry L κ hinf
  obtain ⟨e, he1, he, hL1⟩ := exists_genericFrameLength hinf H hF
  obtain ⟨y, hy⟩ := exists_isGenericTuple hinf isRkFinite_empty ((Fin e ⊕ Fin e) × Fin N)
  set γ : Fin e ⊕ Fin e → Fin N → κ := fun j i => y (j, i)
  set α : Fin e → Fin N → κ := fun i => γ (Sum.inl i)
  set β : Fin e → Fin N → κ := fun i => γ (Sum.inr i)
  have hγ : IsJointlyGeneric L ∅ (fun x : Fin e ⊕ Fin e => Sum.elim α β x) := by
    have : (fun x : Fin e ⊕ Fin e => Sum.elim α β x) = γ := by
      funext x; cases x <;> rfl
    rw [this]; exact hy
  obtain ⟨a, P', Q', hUa, hpar, hdeg, hdet⟩ := exists_specialized_parametrization_det_ne_zero (p := p) hinf H hF he hL1 k hγ
  refine ⟨e, a, he1, hUa, ?_⟩
  set β'' : Fin e → Fin N → κ := fun l n => algebraMap L κ (algebraMap k L (a l n))
  change IsAdditiveCover p L h (wordProduct h β'')
  have hadd : IsAdditiveToMul (wordProduct h β'') := isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUa
  have heqvΘ : ∀ (σ : κ ≃ₐ[L] κ) z, σ • wordProduct h β'' z = wordProduct h β'' fun i => σ (z i) := by
    intro σ z
    refine wordProduct_smul_of_mem_fixingSubgroup H hUa (mem_fixingSubgroup_iff.2 ?_) z
    rintro _ ⟨q, rfl⟩
    exact σ.commutes _
  have hβJG : IsJointlyGeneric L ∅ β := hγ.comp_of_injective isRkFinite_empty Sum.inr_injective
  have hαJG : IsJointlyGeneric L ∅ α := hγ.comp_of_injective isRkFinite_empty Sum.inl_injective
  have hUα : ∀ i, MvPolynomial.aeval (α i) u ≠ 0 := hαJG.aeval_ne_zero H isRkFinite_empty
  have hA : subgroupOfImage h β = genericValuesSubgroup L h := subgroupOfImage_eq_genericValuesSubgroup hinf H hL1 hβJG
  have hconn'' := isConnected_subgroupOfImage hinf H hUa
  have hconnA := isConnected_subgroupOfImage hinf H (hβJG.aeval_ne_zero H isRkFinite_empty)
  have hdimA := he β hβJG
  have hdim'' : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β'') ≤ e := by
    rw [subgroupOfImage_eq_range hadd, MonoidHom.range_eq_map]
    have := (isConnected_top (ι := Fin e) hinf).dim_map_le hG hasBoundedRankSupport_pi hF
      isRkFinite_empty (wordProductHom β'' hadd) (fun σ _ x => (heqvΘ σ x.toAdd).symm)
    rw [dim_top_pi p hinf, Fintype.card_fin] at this
    exact this
  have i0 : Fin e := ⟨0, he1⟩
  have hle : subgroupOfImage h β ≤ subgroupOfImage h β'' := by
    rw [hA]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨γ₀, s, hγ₀, rfl⟩
    have hα0 : IsGenericTuple L ∅ (α i0) := isGenericTuple_iff_isGenericTupleOver.2 (hαJG.isGenericTupleOver_empty isRkFinite_empty i0)
    obtain ⟨σ, -, hσ⟩ := exists_mem_fixingSubgroup_map_eq_of_isGenericTuple isRkFinite_empty hα0 (isGenericTuple_iff_isGenericTupleOver.2 hγ₀)
    obtain ⟨t, ht⟩ := additivePolyEval_surjective p (hpar i0).1 (σ.symm s)
    rw [SetLike.mem_coe, mem_subgroupOfImage hadd]
    refine ⟨fun l => σ (additivePolyEval p (Q' i0 l) t), ?_⟩
    rw [← heqvΘ, ← (hpar i0).2 t, ht, H.eqv σ (α i0) _ (hUα i0), σ.apply_symm_apply]
    congr 1
    funext n
    exact hσ n
  have heqA : subgroupOfImage h β = subgroupOfImage h β'' := (dim_le_dim_and_eq_of_le hG hF hconn'' hconnA hle).2 (hdim''.trans hdimA)
  have hker' : ∀ z, wordProduct h β'' z = 1 → ∀ i, z i ∈ (AlgebraicIndependent.matroid L κ).closure ∅ := by
    intro z hz i
    have := mem_closure_of_wordProduct_eq_one hinf H hF hUa (heqA ▸ hdimA) hz i
    refine Matroid.closure_subset_closure_of_subset_closure ?_ this
    rintro _ ⟨q, rfl⟩
    exact TwistedCharacterCombination.mem_closure_of_isAlgebraic (isAlgebraic_algebraMap _)
  have hr : ∀ γ₀, IsGenericTupleOver L ∅ γ₀ → ∀ s, ∃ z, wordProduct h β'' z = h γ₀ s := by
    intro γ₀ hγ₀ s
    have : h γ₀ s ∈ subgroupOfImage h β'' := by
      rw [← heqA, hA]
      exact Subgroup.subset_closure ⟨γ₀, s, hγ₀, rfl⟩
    exact (mem_subgroupOfImage hadd).1 this
  refine ⟨hadd, ?_, ?_, characterDegreeCondition_of_det_ne_zero hinf H hadd heqvΘ hker' hr hαJG hpar hdeg hdet⟩
  · ext x
    rw [Set.mem_range, SetLike.mem_coe, ← hA, heqA, mem_subgroupOfImage hadd]
  · intro z hz i
    have := hker' z hz i
    rw [mem_closure_iff_isAlgebraic_adjoin, Algebra.adjoin_empty] at this
    exact Subalgebra.isAlgebraic_of_isAlgebraic_bot this

end Desingularization.AbsorbingWords
