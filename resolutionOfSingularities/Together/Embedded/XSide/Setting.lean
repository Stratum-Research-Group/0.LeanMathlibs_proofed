import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.Principalization
import Desingularization.Theorems.QuasiExcellentBases
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Together.Embedded.ELeaves
import Together.Embedded.GoodPoints
import Together.Embedded.XSide.Parts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.XSide

open Desingularization Together.Embedded

theorem setting_range_ι {M : Scheme.{u}} (X : Closeds M) :
    Set.range (reducedSubschemeι X).base = (X : Set M) := by
  have := Scheme.IdealSheafData.range_subschemeι (Scheme.IdealSheafData.vanishingIdeal X)
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  exact this

theorem setting_interior_preimage_eq_empty {M : Scheme.{u}} (X Z : Closeds M)
    (hXcl : (X : Set M) ⊆ closure ((X : Set M) \ (Z : Set M))) :
    interior (preimageCloseds (reducedSubschemeι X) Z : Set (reducedSubscheme X)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨W, hW, hWo⟩ := (reducedSubschemeι X).isClosedEmbedding.isInducing.isOpen_iff.mp
    (isOpen_interior (s := (preimageCloseds (reducedSubschemeι X) Z : Set (reducedSubscheme X))))
  have htX : (reducedSubschemeι X).base t ∈ closure ((X : Set M) \ Z) :=
    hXcl (setting_range_ι X ▸ ⟨t, rfl⟩)
  have htW : (reducedSubschemeι X).base t ∈ W := by rw [← hWo] at ht; exact ht
  obtain ⟨x, hxW, hxX, hxZ⟩ := mem_closure_iff.mp htX W hW htW
  obtain ⟨s, rfl⟩ : x ∈ Set.range (reducedSubschemeι X).base := (setting_range_ι X).symm ▸ hxX
  have hs : s ∈ interior (preimageCloseds (reducedSubschemeι X) Z : Set (reducedSubscheme X)) := by
    rw [← hWo]; exact hxW
  have hs' : s ∈ (preimageCloseds (reducedSubschemeι X) Z : Set (reducedSubscheme X)) := interior_subset hs
  exact hxZ hs'

theorem setting_not_mem_interior {Y : Scheme.{u}} (B : Closeds Y) (y : Y)
    (h : IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) y) :
    y ∉ interior (B : Set Y) := by
  intro hy
  obtain ⟨hreg, U, hyU, n, g, J, hrsop, hD⟩ := h
  have : IsDomain (Y.presheaf.stalk y) :=
    Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isDomain_of_isRegularLocalRing _
  let Q : Spec (Y.presheaf.stalk y) := ⟨⊥, Ideal.isPrime_bot⟩
  have hspec := GoodPoints.fromSpecStalk_specializes (M := Y) Q
  have hη : Y.fromSpecStalk y Q ∈ interior (B : Set Y) := hspec.mem_open isOpen_interior hy
  have hle := GoodPoints.map_le_of_fromSpecStalk_mem B U hyU Q (interior_subset hη)
  rw [hD] at hle
  have hmem : Y.presheaf.germ U.1 y hyU (∏ j ∈ J, g j) ∈ (⊥ : Ideal (Y.presheaf.stalk y)) :=
    hle (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
  rw [Ideal.mem_bot, map_prod, Finset.prod_eq_zero_iff] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ne_zero_of_isRegularSystemOfParameters
    hrsop j hj

theorem settingFacts_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u}) :
    SettingFacts.{u} := by
  intro M E X Z hset
  obtain ⟨⟨hMN, hMQE, hMF⟩, hMreg, -, -, hXcl, hgood⟩ := hset
  have : IsNoetherian M := hMN
  set ι := reducedSubschemeι X with hι
  have : IsLocallyNoetherian (reducedSubscheme X) := LocallyOfFiniteType.isLocallyNoetherian ι
  have : CompactSpace (reducedSubscheme X) := QuasiCompact.compactSpace_of_compactSpace ι
  have hXN : IsNoetherian (reducedSubscheme X) := {}
  have hXF : ∀ x : reducedSubscheme X, HasFFiniteResidueFieldAt (reducedSubscheme X) x :=
    hasFFiniteResidueFieldAt_of_lft hG hFF ι hMF
  have hXQE : IsQuasiExcellent (reducedSubscheme X) := by
    refine isQuasiExcellent_of_lft_of_ring ι hMQE fun U hU C _ _ _ => hFT _ C hU ?_
    have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
    have : LocallyOfFiniteType U.2.fromSpec := locallyOfFiniteType_of_isOpenImmersion U.2.fromSpec
    exact hasFFiniteResidueFields_of_spec _ fun x => hasFFiniteResidueFieldAt_of_lft hG hFF U.2.fromSpec hMF x
  have hgoodX : ∀ x : reducedSubscheme X, ι.base x ∉ (Z : Set M) →
      IsRegularLocalRing ((reducedSubscheme X).presheaf.stalk x) ∧
      IsStrictNormalCrossingsAt
        (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds ι E)) x := by
    intro x hxZ
    have : IsRegularLocalRing (M.presheaf.stalk (ι.base x)) := hMreg _
    have hg : GoodAt E X (ι.base x) := hgood _ (setting_range_ι X ▸ ⟨x, rfl⟩) hxZ
    exact ⟨GoodPoints.isRegularLocalRing_stalk_subscheme_of_goodAt x hg,
      GoodPoints.isStrictNormalCrossingsAt_subscheme_of_goodAt x hg (preimageCloseds ι E) ⊤ trivial rfl⟩
  have hZint := setting_interior_preimage_eq_empty X Z hXcl
  refine ⟨⟨hXN, hXQE, hXF⟩, Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal M X, hZint, ?_, hgoodX⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hne : ¬ interior (preimageCloseds ι E : Set (reducedSubscheme X)) ⊆
      (preimageCloseds ι Z : Set (reducedSubscheme X)) := by
    intro hsub
    have := interior_maximal hsub isOpen_interior
    rw [hZint] at this
    exact this hx
  obtain ⟨y, hyE, hyZ⟩ := Set.not_subset.mp hne
  exact setting_not_mem_interior _ y (hgoodX y hyZ).2 hyE

end Together.Embedded.XSide
