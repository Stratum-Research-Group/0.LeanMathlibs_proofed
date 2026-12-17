import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ImageClosure
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.TypeStabilizer
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

lemma exists_mem_le_natRelRank_of_le_genericDim {G' : Type*} [Group G'] [MulDistribMulAction (κ ≃ₐ[L] κ) G'] {n : ℕ}
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G' n)
    {H' : Subgroup G'} {e : ℕ}
    (hd : (e : ℕ∞) ≤ genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) H') {B₀ : Set κ}
    (hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀) :
    ∃ x ∈ H', e ≤ natRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ x := by
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  obtain ⟨x, hx, hmax⟩ := exists_natRelRank_max hG hF hB₀.isRkFinite H'
  refine ⟨x, hx, ?_⟩
  have : genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) H' ≤
      relRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B₀ x :=
    iInf₂_le_of_le B₀ hB₀ (iSup₂_le fun y hy => by
      rw [← cast_natRelRank hG hF hB₀.isRkFinite, ← cast_natRelRank hG hF hB₀.isRkFinite]; exact_mod_cast hmax y hy)
  rw [← cast_natRelRank hG hF hB₀.isRkFinite] at this
  exact_mod_cast hd.trans this

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : IsEquivariantAdditiveFamily h u)
include hinf H

lemma mem_closure_of_thetaProduct_eq_one {n : ℕ} (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    {β : Fin e → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0)
    (hd : (e : ℕ∞) ≤ genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (imageClosure h β))
    {z : Fin e → κ} (hz : thetaProduct h β z = 1) (i : Fin e) :
    z i ∈ (AlgebraicIndependent.matroid L κ).closure
      (range fun x : Fin e × Fin N => β x.1 x.2) := by
  set B₀ := (AlgebraicIndependent.matroid L κ).closure
    (range fun x : Fin e × Fin N => β x.1 x.2)
  have hB₀ : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B₀ := isFiniteRankFlat_closure (isRkFinite_range_uncurry β)
  have hadd := isAdditive_thetaProduct_of_aeval_ne_zero hinf H hU
  obtain ⟨x, hx, hrk⟩ := exists_mem_le_natRelRank_of_le_genericDim hinf hF (H' := imageClosure h β) hd hB₀
  obtain ⟨y, rfl⟩ := (mem_imageClosure_iff hadd).1 hx
  exact mem_of_eq_one_of_le_natRelRank hinf hF hadd hB₀
    (fun σ hσ z => smul_thetaProduct_of_mem_fixingSubgroup H hU (mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_rfl)) z) hrk hz i

lemma imageClosure_eq_genericSubgroup {e : ℕ}
    (hL1 : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
      IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) → ∀ s, ∃ z, thetaProduct h β z = h α s)
    {β : Fin e → Fin N → κ} (hβ : IsJointlyGeneric L ∅ β) : imageClosure h β = genericSubgroup L h := by
  have hU := hβ.aeval_ne_zero H isRkFinite_empty
  have hadd := isAdditive_thetaProduct_of_aeval_ne_zero hinf H hU
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨z, rfl⟩
    exact thetaProduct_mem (K := genericSubgroup L h)
      (fun j s => Subgroup.subset_closure ⟨β j, s, hβ.isAlgebraicallyGenericOver isRkFinite_empty j, rfl⟩) z
  · rintro _ ⟨α, s, hα, rfl⟩
    set Sβ := range fun x : Fin e × Fin N => β x.1 x.2
    have fS : (AlgebraicIndependent.matroid L κ).IsRkFinite (range α ∪ Sβ) :=
      (isRkFinite_range_of_finite α).union (isRkFinite_range_uncurry β)
    obtain ⟨y, hy⟩ := exists_isGenericOver hinf fS (Fin e × Fin N)
    set β' : Fin e → Fin N → κ := fun j i => y (j, i)
    have hβ' : IsJointlyGeneric L (range α ∪ Sβ) β' := hy
    have h1 : IsJointlyGeneric L ∅ (Fin.cons α β' : Fin (e + 1) → Fin N → κ) := by
      refine isJointlyGeneric_cons (isGenericOver_iff_isAlgebraicallyGenericOver.2 hα) ?_
      rw [empty_union]
      exact isGenericOver_mono (isRkFinite_range_of_finite α) fS subset_union_left hβ'
    have hU' := h1.aeval_ne_zero H isRkFinite_empty
    have hadd' := isAdditive_thetaProduct_of_aeval_ne_zero hinf H (fun j => hU' j.succ)
    obtain ⟨z, hz⟩ := hL1 α β' h1 s
    rw [← hz]
    refine thetaProduct_mem (fun j t => ?_) z
    have h2 : IsJointlyGeneric L ∅ (Fin.cons (β' j) β : Fin (e + 1) → Fin N → κ) := by
      have g1 : IsGenericOver L (range α ∪ Sβ) (β' j) := by
        exact IsGenericOver.comp fS (hβ' : IsGenericOver L _ _) (f := fun i : Fin N => (j, i))
          fun a b hab => (Prod.ext_iff.1 hab).2
      have g2 : IsGenericOver L (∅ ∪ Sβ) (β' j) := by
        rw [empty_union]; exact isGenericOver_mono (isRkFinite_range_uncurry β) fS subset_union_right g1
      exact isGenericOver_of_range_eq_union ((range_uncurry_cons _ _).trans (union_comm _ _)) (by rw [card_fin_succ_prod, add_comm]) hβ g2
    obtain ⟨w, hw⟩ := hL1 (β' j) β h2 t
    rw [← hw]
    exact Subgroup.subset_closure ⟨w, rfl⟩

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
