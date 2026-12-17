import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicMatroid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TensorProductDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsomorphismOfEqualTranscendenceDegree

open Algebra Set TensorProduct Cardinal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {K P Q κ : Type*} [Field K] [CommRing P] [CommRing Q] [CommRing κ] [IsDomain P]
  [IsDomain Q] [IsDomain κ] [Algebra K P] [Algebra K Q] [Algebra K κ]

theorem injective_of_indep_image (ψ : P →ₐ[K] κ) {z : Set P} (hz : ∀ x, x ∈ (algebraicMatroid K P).closure z)
    (hi : InjOn ψ z) (hind : (algebraicMatroid K κ).Indep (ψ '' z)) : Function.Injective ψ := by
  have h1 : AlgebraicIndependent K (ψ ∘ ((↑) : z → P)) :=
    (AlgebraicIndependent.matroid_indep_iff.mp hind).comp
      (fun x : z => (⟨ψ x, x, x.2, rfl⟩ : ψ '' z))
      (fun a b h => Subtype.ext (hi a.2 b.2 (congrArg Subtype.val h)))
  rw [injective_iff_map_eq_zero]
  intro t ht
  by_contra h0
  have := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker ψ.toRingHom) h0 ht
    (mem_closure_iff_isAlgebraic_adjoin.mp (hz t))
  obtain ⟨⟨d, hd⟩, hd1, hd2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  have hd' : d ∈ adjoin K (range ((↑) : z → P)) := by rwa [Subtype.range_coe]
  rw [adjoin_range_eq_range_aeval] at hd'
  obtain ⟨p, rfl⟩ := hd'
  have h2 : MvPolynomial.aeval (ψ ∘ ((↑) : z → P)) p = 0 := by
    have h3 : ψ (MvPolynomial.aeval ((↑) : z → P) p) = 0 := hd1
    rw [← h3, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  have h4 := algebraicIndependent_iff.mp h1 p h2
  subst h4
  exact hd2 (Subtype.ext (map_zero _))

theorem trdeg_lt_of_isRkFinite_range (φ : P →ₐ[K] κ) (hφ : Function.Injective φ)
    (h : (algebraicMatroid K κ).IsRkFinite (range φ)) : trdeg K P < ℵ₀ := by
  obtain ⟨s, hs⟩ := (algebraicMatroid K P).exists_isBase
  have h1 : (φ '' s).Finite :=
    h.finite_of_indep_subset (indep_image_of_injective φ hφ hs.indep) (image_subset_range _ _)
  have h2 : s.Finite := h1.of_finite_image hφ.injOn
  rw [← (AlgebraicIndependent.matroid_isBase_iff.mp hs).cardinalMk_eq_trdeg]
  exact h2.lt_aleph0

theorem productMap_injective_of_eRk_union_eq_add [IsAlgClosed K] (f : P →ₐ[K] κ) (g : Q →ₐ[K] κ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (ff : (algebraicMatroid K κ).IsRkFinite (range f)) (fg : (algebraicMatroid K κ).IsRkFinite (range g))
    (h : (algebraicMatroid K κ).eRk (range f ∪ range g) = (algebraicMatroid K κ).eRk (range f) + (algebraicMatroid K κ).eRk (range g)) :
    Function.Injective (Algebra.TensorProduct.productMap f g) := by
  have := isDomain_tensorProduct (K := K) (P := P) (Q := Q)
  obtain ⟨u, hu⟩ := (algebraicMatroid K P).exists_isBasis univ
  obtain ⟨w, hw⟩ := (algebraicMatroid K Q).exists_isBasis univ
  have hu' := isBasis_image_of_injective f hf hu
  have hw' := isBasis_image_of_injective g hg hw
  rw [image_univ] at hu' hw'
  obtain ⟨hind, hdis⟩ := indep_union_and_disjoint_of_eRk_union_eq_add _ hu' hw' (ff.finite_of_isBasis hu')
    (fg.finite_of_isBasis hw') h
  let l : P →ₐ[K] P ⊗[K] Q := Algebra.TensorProduct.includeLeft
  let r : Q →ₐ[K] P ⊗[K] Q := Algebra.TensorProduct.includeRight
  have hl : Function.Injective l := fun a b h => hf (by
    simpa [l] using congrArg (Algebra.TensorProduct.productMap f g) h)
  have hr : Function.Injective r := fun a b h => hg (by
    simpa [r] using congrArg (Algebra.TensorProduct.productMap f g) h)
  refine injective_of_indep_image _ (z := l '' u ∪ r '' w) (fun x => ?_) ?_ ?_
  · rw [← coe_matroidClosureSubalgebra, SetLike.mem_coe]
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | tmul p q =>
      have : p ⊗ₜ[K] q = l p * r q := by simp [l, r]
      rw [this]
      refine mul_mem ?_ ?_ <;> rw [← SetLike.mem_coe, coe_matroidClosureSubalgebra]
      · exact Matroid.closure_subset_closure _ subset_union_left
          (map_mem_closure_image l hl (hu.subset_closure (mem_univ p)))
      · exact Matroid.closure_subset_closure _ subset_union_right
          (map_mem_closure_image r hr (hw.subset_closure (mem_univ q)))
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) hab <;>
      simp [l, r] at hab
    · rw [hf hab]
    · exact (hdis.ne_of_mem ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab).elim
    · exact (hdis.ne_of_mem ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩ hab.symm).elim
    · rw [hg hab]
  · convert hind using 1
    simp [image_union, image_image, l, r]

theorem closure_adjoin (s : Set κ) : (algebraicMatroid K κ).closure (adjoin K s : Set κ) = (algebraicMatroid K κ).closure s :=
  subset_antisymm (Matroid.closure_subset_closure_of_subset_closure (adjoin_subset_closure s))
    (Matroid.closure_subset_closure _ subset_adjoin)

theorem eRk_union_eq_add_of_closure_eq {α : Type*} (N : Matroid α) {B C B' C' : Set α}
    (hB : N.closure B' = N.closure B) (hC : N.closure C' = N.closure C)
    (h : N.eRk (B ∪ C) = N.eRk B + N.eRk C) : N.eRk (B' ∪ C') = N.eRk B' + N.eRk C' := by
  rw [← N.eRk_closure_eq, ← N.closure_union_closure_left_eq, ← N.closure_union_closure_right_eq,
    hB, hC, N.closure_union_closure_left_eq, N.closure_union_closure_right_eq, N.eRk_closure_eq,
    h, ← N.eRk_closure_eq B', ← N.eRk_closure_eq C', hB, hC, N.eRk_closure_eq, N.eRk_closure_eq]

theorem isRkFinite_of_closure_eq {α : Type*} (N : Matroid α) {B B' : Set α}
    (hB : N.closure B' = N.closure B) (h : N.IsRkFinite B) : N.IsRkFinite B' := by
  rw [← Matroid.isRkFinite_closure_iff, hB, Matroid.isRkFinite_closure_iff]; exact h
end

universe v

theorem exists_algEquiv_eqOn_of_eRk_union_eq_add {K κ : Type v} [Field K] [Field κ] [Algebra K κ] [IsAlgClosed K] [IsAlgClosed κ]
    {B C : Set κ} (σ : κ ≃ₐ[K] κ) (fB : (algebraicMatroid K κ).IsRkFinite B) (fC : (algebraicMatroid K κ).IsRkFinite C)
    (h1 : (algebraicMatroid K κ).eRk (B ∪ C) = (algebraicMatroid K κ).eRk B + (algebraicMatroid K κ).eRk C)
    (h2 : (algebraicMatroid K κ).eRk (B ∪ σ '' C) = (algebraicMatroid K κ).eRk B + (algebraicMatroid K κ).eRk (σ '' C)) :
    ∃ τ : κ ≃ₐ[K] κ, (∀ x ∈ B, τ x = x) ∧ ∀ x ∈ C, τ x = σ x := by
  let f := (adjoin K B).val
  let g := (adjoin K C).val
  let g' := σ.toAlgHom.comp g
  have hf : (algebraicMatroid K κ).closure (range f) = (algebraicMatroid K κ).closure B := by
    rw [← closure_adjoin B]; simp [f]
  have hg : (algebraicMatroid K κ).closure (range g) = (algebraicMatroid K κ).closure C := by
    rw [← closure_adjoin C]; simp [g]
  have hg' : (algebraicMatroid K κ).closure (range g') = (algebraicMatroid K κ).closure (σ '' C) := by
    have : range g' = σ '' range g := by simp only [g', AlgHom.coe_comp, range_comp]; rfl
    rw [this, closure_image_algEquiv, closure_image_algEquiv, hg]
  have fC' : (algebraicMatroid K κ).IsRkFinite (σ '' C) := by
    rw [← Matroid.eRk_lt_top_iff] at fC ⊢
    exact (eRk_image_of_injective σ.toAlgHom σ.injective C).symm ▸ fC
  have i1 := productMap_injective_of_eRk_union_eq_add f g Subtype.val_injective Subtype.val_injective
    (isRkFinite_of_closure_eq _ hf fB) (isRkFinite_of_closure_eq _ hg fC) (eRk_union_eq_add_of_closure_eq _ hf hg h1)
  have i2 := productMap_injective_of_eRk_union_eq_add f g' Subtype.val_injective
    (σ.injective.comp Subtype.val_injective)
    (isRkFinite_of_closure_eq _ hf fB) (isRkFinite_of_closure_eq _ hg' fC') (eRk_union_eq_add_of_closure_eq _ hf hg' h2)
  have := i1.isDomain (Algebra.TensorProduct.productMap f g).toRingHom
  have hfin : (algebraicMatroid K κ).IsRkFinite (range (Algebra.TensorProduct.productMap f g)) := by
    refine (fB.union fC).closure.subset ?_
    have : (Algebra.TensorProduct.productMap f g).range ≤ matroidClosureSubalgebra K (B ∪ C) := by
      rw [Algebra.TensorProduct.productMap_range, Subalgebra.range_val, Subalgebra.range_val,
        ← adjoin_union]
      intro x hx
      rw [← SetLike.mem_coe, coe_matroidClosureSubalgebra]
      exact adjoin_subset_closure _ hx
    rw [← coe_matroidClosureSubalgebra]
    exact this
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_injective (trdeg_lt_of_isRkFinite_range _ i1 hfin) _ _ i1 i2
  refine ⟨τ, fun x hx => ?_, fun x hx => ?_⟩
  · simpa [f] using hτ (⟨x, subset_adjoin hx⟩ ⊗ₜ 1)
  · simpa [g, g'] using hτ (1 ⊗ₜ ⟨x, subset_adjoin hx⟩)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
