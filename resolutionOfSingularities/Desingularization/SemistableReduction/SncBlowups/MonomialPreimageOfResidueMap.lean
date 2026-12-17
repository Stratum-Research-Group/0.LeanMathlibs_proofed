import Desingularization.SemistableReduction.SncBlowups.ImageAlgebra
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ξ : Subalgebra k K}
  {ρ : ξ →ₐ[k] K'}

theorem isMonomialIdeal_preimage_of_isResidueMap (hρ : IsResidueMap ξ ρ) {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {π' J' : Desingularization.LogRegularModels.IdealSheaf k K'} {R : Subalgebra k K}
    (hRξ : R ≤ ξ) (hiff : ∀ R'', (R'' ∈ restrictSpace X ρ ∧ LiesOverPoint X ρ R'' R) ↔ R'' = residueImage ρ R)
    (hJs : Desingularization.LogRegularModels.spanIn (residueImage ρ R) (J' (residueImage ρ R)) = J' (residueImage ρ R)) (hJm : Desingularization.LogRegularModels.IsMonomialIdeal π' J' (residueImage ρ R))
    (hlift : ∀ m' ∈ Desingularization.LogRegularModels.monomials π' (residueImage ρ R), ∃ m : ξ, (m : K) ∈ R ∧ (m : K) ≠ 0 ∧ π R ⊆ Desingularization.LogRegularModels.radical R {(m : K)} ∧ ρ m = m')
    {S0 : Set K} (hcl : closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R S0) (hS0 : S0 ⊆ Desingularization.LogRegularModels.monomials π R) :
    Desingularization.LogRegularModels.IsMonomialIdeal π (preimageIdeal X ρ J') R := by
  set R' := residueImage ρ R with hR'
  have hmem : ∀ f, f ∈ preimageIdeal X ρ J' R ↔ f ∈ R ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ J' R' := by
    intro f
    constructor
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun h => hf h R' ((hiff R').2 rfl).1 ((hiff R').2 rfl).2⟩
    · rintro ⟨hfR, hf⟩
      refine ⟨hfR, fun h R'' hR'' hb => ?_⟩
      rw [(hiff R'').1 ⟨hR'', hb⟩]
      exact hf h
  set L : Set K := {m | m ∈ Desingularization.LogRegularModels.monomials π R ∧ ∀ h : m ∈ ξ, ρ ⟨m, h⟩ ∈ J' R'} with hL
  have hLR : L ⊆ R := fun m hm => hm.1.1
  have hJsub : ∀ z, z ∈ Submodule.span R' (J' R') → z ∈ J' R' := fun z hz => by
    rw [← hJs]; exact hz
  have hcl0 : ∀ f ∈ closureIdeal ξ R, f ∈ preimageIdeal X ρ J' R := by
    intro f hf
    refine (hmem f).2 ⟨hf.1, fun h => ?_⟩
    have hn : ¬ Desingularization.LogRegularModels.IsUnitIn ξ f := (hf.2 hRξ).2
    have : ρ ⟨f, h⟩ = 0 := (hρ.2 ⟨f, h⟩).2 hn
    rw [this]
    exact hJsub 0 (zero_mem _)
  have hspan : Desingularization.LogRegularModels.spanIn R (S0 ∪ L) ⊆ preimageIdeal X ρ J' R := by
    intro x hx
    change x ∈ Submodule.span R (S0 ∪ L) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact hcl0 x (by rw [hcl]; exact Submodule.subset_span hx)
      · exact (hmem x).2 ⟨hLR hx, hx.2⟩
    | zero => exact hcl0 0 ⟨R.zero_mem, fun _ => ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := (hmem x).1 hx
      obtain ⟨hy1, hy2⟩ := (hmem y).1 hy
      refine (hmem _).2 ⟨R.add_mem hx1 hy1, fun h => ?_⟩
      have : (⟨x + y, h⟩ : ξ) = ⟨x, hRξ hx1⟩ + ⟨y, hRξ hy1⟩ := rfl
      rw [this, map_add]
      exact hJsub _ (add_mem (Submodule.subset_span (hx2 _)) (Submodule.subset_span (hy2 _)))
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := (hmem x).1 hx
      have hax : a • x ∈ R := by rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx1
      refine (hmem _).2 ⟨hax, fun h => ?_⟩
      have : (⟨a • x, h⟩ : ξ) = ⟨(a : K), hRξ a.2⟩ * ⟨x, hRξ hx1⟩ :=
        Subtype.ext (by simp [Subalgebra.smul_def])
      rw [this, map_mul]
      have h2 := Submodule.smul_mem (Submodule.span R' (J' R'))
        (⟨ρ ⟨(a : K), hRξ a.2⟩, map_mem_imageAlgebra _ a.2⟩ : R') (Submodule.subset_span (hx2 (hRξ hx1)))
      rw [Subalgebra.smul_def, smul_eq_mul] at h2
      exact hJsub _ h2
  have heq : preimageIdeal X ρ J' R = Desingularization.LogRegularModels.spanIn R (S0 ∪ L) := by
    apply Set.Subset.antisymm _ hspan
    intro f hf
    obtain ⟨hfR, hf'⟩ := (hmem f).1 hf
    have hz : ρ ⟨f, hRξ hfR⟩ ∈ Desingularization.LogRegularModels.spanIn R' (J' R' ∩ Desingularization.LogRegularModels.monomials π' R') := by
      have := hf' (hRξ hfR)
      rw [hJm] at this
      exact this
    obtain ⟨g, hg, hgf⟩ := exists_lift_of_mem_spanIn_image (R := R) (L := L) (fun z hz => by
      obtain ⟨m, hmR, hm0, hmπ, rfl⟩ := hlift z hz.2
      refine ⟨m, ⟨⟨hmR, hm0, hmπ⟩, fun h => ?_⟩, rfl⟩
      have : (⟨(m : K), h⟩ : ξ) = m := rfl
      rw [this]; exact hz.1) _ hz
    have hgR : (g : K) ∈ R := spanIn_subset_of_subset hLR hg
    have hd : f - g ∈ closureIdeal ξ R := by
      refine ⟨R.sub_mem hfR hgR, fun _ => ⟨ξ.sub_mem (hRξ hfR) g.2, fun hu => ?_⟩⟩
      have h0 : ρ (⟨f, hRξ hfR⟩ - g) = 0 := by rw [map_sub, hgf, sub_self]
      exact (hρ.2 _).1 h0 hu
    rw [hcl] at hd
    have : f = (f - g) + g := by ring
    rw [this]
    exact add_mem (Submodule.span_mono Set.subset_union_left hd)
      (Submodule.span_mono Set.subset_union_right hg)
  exact isMonomialIdeal_of_eq_spanIn heq (Set.union_subset hS0 fun m hm => hm.1)

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
