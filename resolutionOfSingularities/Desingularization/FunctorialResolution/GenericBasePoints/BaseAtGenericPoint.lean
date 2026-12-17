import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.FunctorialResolution.AffineOpenRestriction.OpenVarieties
import Desingularization.FunctorialResolution.StagesAreNormalizedBlowups
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.FunctorialResolution Topology

universe u

namespace Desingularization.FunctorialResolution.GenericBasePoints

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

lemma exists_open_singularLocus_subset_closure [PerfectField k] (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) (hξ : R.IsGenericSingularPoint V ξ) :
    ∃ U : V.scheme.Opens, ξ ∈ U ∧ R.singularImage V ∩ (U : Set V.scheme) ⊆ closure {ξ} := by
  have hξ' := hξ
  unfold FunctorialBlowupTower.IsGenericSingularPoint at hξ'
  haveI := noetherianSpace_variety V
  obtain ⟨𝒮, h𝒮fin, h𝒮closed, h𝒮irr, h𝒮eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      (SmoothBaseChangeOfTower.singularLocus_closed R V)
  let 𝒜 : Set (Set V.scheme) := {t | t ∈ 𝒮 ∧ ξ ∉ t}
  have h𝒜fin : 𝒜.Finite := h𝒮fin.subset fun t ht => ht.1
  have hclosed : IsClosed (⋃₀ 𝒜) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion h𝒜fin fun t ht => h𝒮closed t ht.1
  refine ⟨⟨(⋃₀ 𝒜)ᶜ, hclosed.isOpen_compl⟩, ?_, ?_⟩
  · show ξ ∈ (⋃₀ 𝒜)ᶜ
    rintro ⟨t, ht, hξt⟩
    exact ht.2 hξt
  · rintro x ⟨hxS, hxU⟩
    have hxU' : x ∉ ⋃₀ 𝒜 := hxU
    rw [h𝒮eq] at hxS
    obtain ⟨t, ht𝒮, hxt⟩ := hxS
    have hξt : ξ ∈ t := by
      by_contra hξt
      exact hxU' ⟨t, ⟨ht𝒮, hξt⟩, hxt⟩
    have hcl : closure {(h𝒮irr t ht𝒮).genericPoint} = t := by
      rw [(h𝒮irr t ht𝒮).genericPoint_closure_eq, (h𝒮closed t ht𝒮).closure_eq]
    have hηt : (h𝒮irr t ht𝒮).genericPoint ∈ t := by
      have := subset_closure (Set.mem_singleton (h𝒮irr t ht𝒮).genericPoint)
      rwa [hcl] at this
    have hηS : (h𝒮irr t ht𝒮).genericPoint ∈ R.singularImage V := by
      rw [h𝒮eq]; exact ⟨t, ht𝒮, hηt⟩
    have hspec : (h𝒮irr t ht𝒮).genericPoint ⤳ ξ := by
      rw [specializes_iff_mem_closure, hcl]; exact hξt
    have heq := hξ'.2 _ hηS hspec
    rw [← heq, hcl]
    exact hxt

lemma mem_basicOpen_iff_notMem_primeIdeal {X : Scheme.{u}} [IsAffine X] (x : X) (g : Γ(X, ⊤)) :
    x ∈ X.basicOpen g ↔ g ∉ ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal := by
  have hU := isAffineOpen_top X
  have h := hU.fromSpec_preimage_basicOpen g
  have key : x ∈ X.basicOpen g ↔
      hU.primeIdealOf ⟨x, trivial⟩ ∈ (TopologicalSpace.Opens.map hU.fromSpec.base).obj (X.basicOpen g) := by
    show _ ↔ hU.fromSpec.base (hU.primeIdealOf ⟨x, trivial⟩) ∈ X.basicOpen g
    rw [hU.fromSpec_primeIdealOf]
  rw [key, h]
  exact Iff.rfl

lemma nonempty_baseAt_open [PerfectField k] (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) (hξ : R.IsGenericSingularPoint V ξ) (U : V.scheme.Opens) [IsAffine U]
    (hξU : ξ ∈ U) (hsub : R.singularImage V ∩ (U : Set V.scheme) ⊆ closure {ξ}) (𝔞 : Ideal Γ((AffineOpenRestriction.openVariety V U).scheme, ⊤))
    (hnorm : IsNormalizedTowerCenter R (AffineOpenRestriction.openVariety V U) 𝔞)
    (hcan : ∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y (AffineOpenRestriction.openVariety V U),
      𝔞.map b₁.f.appTop.hom = 𝔞.map b₂.f.appTop.hom) :
    Nonempty (TowerBase R (AffineOpenRestriction.openVariety V U) (⟨ξ, hξU⟩ : U)) := by
  have hξ' := hξ
  unfold FunctorialBlowupTower.IsGenericSingularPoint at hξ'
  haveI hAff : IsAffine (AffineOpenRestriction.openVariety V U).scheme := ‹IsAffine U›
  have hsm : Smooth U.ι := inferInstance
  let a : SmoothMorphism (AffineOpenRestriction.openVariety V U) V := ⟨U.ι, hsm, rfl⟩
  have hind : Topology.IsInducing (U.ι : (AffineOpenRestriction.openVariety V U).scheme → V.scheme) :=
    U.ι.isOpenEmbedding.isInducing
  have hmem : ∀ x : (AffineOpenRestriction.openVariety V U).scheme,
      x ∈ R.singularImage (AffineOpenRestriction.openVariety V U) ↔ U.ι x ∈ R.singularImage V := by
    intro x
    rw [SmoothBaseChangeOfTower.singularLocus_eq_preimage R a]
    exact Iff.rfl
  have hw : (⟨ξ, hξU⟩ : U) ∈ R.singularImage (AffineOpenRestriction.openVariety V U) :=
    (hmem _).2 hξ'.1
  have hspec : ∀ x : (AffineOpenRestriction.openVariety V U).scheme,
      x ∈ R.singularImage (AffineOpenRestriction.openVariety V U) → (⟨ξ, hξU⟩ : U) ⤳ x := by
    intro x hx
    have hxU : U.ι x ∈ (U : Set V.scheme) := x.2
    have h1 : U.ι x ∈ closure {ξ} := hsub ⟨(hmem x).1 hx, hxU⟩
    rw [← specializes_iff_mem_closure] at h1
    exact hind.specializes_iff.1 h1
  have key : ∀ f : Γ((AffineOpenRestriction.openVariety V U).scheme, ⊤),
      R.singularImage (AffineOpenRestriction.openVariety V U) ⊆
          (AffineOpenRestriction.openVariety V U).scheme.zeroLocus {f} ↔
        f ∈ ((isAffineOpen_top (AffineOpenRestriction.openVariety V U).scheme).primeIdealOf
          ⟨(⟨ξ, hξU⟩ : U), trivial⟩).asIdeal := by
    intro f
    have hb := mem_basicOpen_iff_notMem_primeIdeal
      (X := (AffineOpenRestriction.openVariety V U).scheme) (⟨ξ, hξU⟩ : U) f
    constructor
    · intro h
      have hz := (Scheme.mem_zeroLocus_iff _ _ _).1 (h hw)
      by_contra hf
      exact hz f rfl (hb.2 hf)
    · intro hf x hx
      have hz : (⟨ξ, hξU⟩ : U) ∈ (AffineOpenRestriction.openVariety V U).scheme.zeroLocus {f} := by
        refine (Scheme.mem_zeroLocus_iff _ _ _).2 ?_
        rintro g rfl hg
        exact hb.1 hg hf
      exact (hspec x hx).mem_closed (Scheme.zeroLocus_isClosed _ _) hz
  refine ⟨⟨hAff, ?_, ?_, 𝔞, hnorm, hcan⟩⟩
  · refine ⟨hw, fun x hx hxw => ?_⟩
    have h2 : U.ι x ⤳ ξ := hxw.map U.ι.continuous
    exact U.ι.isOpenEmbedding.injective (hξ'.2 _ ((hmem x).1 hx) h2)
  · unfold singularLocusIdeal primeOfPoint
    apply le_antisymm
    · rw [Ideal.span_le]
      intro f hf
      exact (key f).1 hf
    · intro f hf
      exact Ideal.subset_span ((key f).2 hf)

theorem exists_base_at_generic_point_of_normalized_tower (hN5 : Desingularization.FunctorialResolution.Ingredients.ExistsCanonicalNormalizedTowerCenter.{u}) : Desingularization.FunctorialResolution.TowerBaseExists.{u} := by
  intro k _ _ p _ _ j R V ξ hξ
  obtain ⟨U, hξU, hsub⟩ := exists_open_singularLocus_subset_closure R V ξ hξ
  obtain ⟨U', hU'aff, hξU', hU'U⟩ := exists_isAffineOpen_mem_and_subset hξU
  haveI : IsAffine U' := hU'aff
  have hsub' : R.singularImage V ∩ (U' : Set V.scheme) ⊆ closure {ξ} :=
    fun x hx => hsub ⟨hx.1, hU'U hx.2⟩
  have hAff : IsAffine (AffineOpenRestriction.openVariety V U').scheme := ‹IsAffine U'›
  obtain ⟨𝔞, hnorm, hcan⟩ := hN5 k p j R (AffineOpenRestriction.openVariety V U') hAff
  have hsm : Smooth U'.ι := inferInstance
  exact ⟨AffineOpenRestriction.openVariety V U', ⟨U'.ι, hsm, rfl⟩, (⟨ξ, hξU'⟩ : U'), rfl,
    nonempty_baseAt_open R V ξ hξ U' hξU' hsub' 𝔞 hnorm hcan⟩

theorem exists_base_at_generic_point : Desingularization.FunctorialResolution.TowerBaseExists.{u} := by
  exact exists_base_at_generic_point_of_normalized_tower tower_stages_normalizedBlowups

end Desingularization.FunctorialResolution.GenericBasePoints
