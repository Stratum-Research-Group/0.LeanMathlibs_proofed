import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.FlatUnramifiedRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdealSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isRegularLocalRing_stalk_of_etale [Etale f] (y : Y) [IsRegularLocalRing (X.presheaf.stalk (f y))] :
    IsRegularLocalRing (Y.presheaf.stalk y) ∧
      ringKrullDim (Y.presheaf.stalk y) = ringKrullDim (X.presheaf.stalk (f y)) ∧
      (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom = maximalIdeal (Y.presheaf.stalk y) := by
  have : IsLocalHom (f.stalkMap y).hom := inferInstance
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isRegularLocalRing_of_flat_unramified (f.stalkMap y).hom (Flat.stalkMap f y) (FormallyUnramified.stalkMap f y)
    (LocallyOfFiniteType.stalkMap f y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {g : α → β}
    (hc : Continuous g) (ho : IsOpenMap g) {Z : Set β} (hZc : IsClosed Z) (hZ : IsNowhereDense Z) :
    IsNowhereDense (g ⁻¹' Z) := by
  rw [(hZc.preimage hc).isNowhereDense_iff]
  rw [hZc.isNowhereDense_iff] at hZ
  rw [Set.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 : g '' interior (g ⁻¹' Z) ⊆ interior Z :=
    interior_maximal (s := Z) (by rintro _ ⟨b, hb, rfl⟩; exact (interior_subset hb : b ∈ g ⁻¹' Z)) (ho _ isOpen_interior)
  rw [hZ] at h1
  exact h1 ⟨a, ha, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isLocallyPrincipalNonZeroDivisor_comap {I : X.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I) [Flat f] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap f) := by
  intro x
  obtain ⟨U, a, hxU, ha, hIU⟩ := hI (f.base x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (a := x) (u := f ⁻¹ᵁ U.1) hxU (f ⁻¹ᵁ U.1).2
  have e : (V : Y.Opens) ≤ f ⁻¹ᵁ U.1 := hVU
  refine ⟨⟨V, hV⟩, (f.appLE U.1 V e).hom a, hxV, ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.map_mem_nonZeroDivisors_of_flat _ (HasRingHomProperty.appLE (P := @Flat) f inferInstance U ⟨V, hV⟩ e) ha
  · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image I f U ⟨V, hV⟩ e {a} hIU, Set.image_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.natCast_mem_comap {I : X.IdealSheafData} (q : ℕ) (hq : ∀ U : X.affineOpens, (q : Γ(X, U)) ∈ I.ideal U)
    (V : Y.affineOpens) : (q : Γ(Y, V)) ∈ (I.comap f).ideal V := by
  have hle : Ideal.span {(q : Γ(Y, V))} ≤ (I.comap f).ideal V := by
    rw [V.2.ideal_le_iff]
    intro y hy
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ (I.comap f) V y hy, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_comap, Ideal.map_span,
      Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff, map_natCast]
    obtain ⟨U, hU⟩ := _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem (f.base y)
    have h1 : ((q : ℕ) : X.presheaf.stalk (f y)) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal I (f y) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ I U (f y) hU]
      have := Ideal.mem_map_of_mem (X.presheaf.germ U.1 (f y) hU).hom (hq U)
      rwa [map_natCast] at this
    have := Ideal.mem_map_of_mem (f.stalkMap y).hom h1
    rwa [map_natCast] at this
  exact hle (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNormalCrossingsAt_comap [Etale f] {ι : Type} (B : ι → Set X) (I : X.IdealSheafData) (y : Y)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I (f y)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt Y (fun n => f ⁻¹' B n) (I.comap f) y := by
  obtain ⟨hreg, m, z, hz, hdim, ⟨σ, hσ, hcol⟩, ⟨U, g, hxU, hg, hIU⟩, hsupp⟩ := h
  have := hreg
  obtain ⟨hreg', hdim', hmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isRegularLocalRing_stalk_of_etale f y
  refine ⟨hreg', m, fun i => (f.stalkMap y).hom (z i), ?_, hdim'.trans hdim, ?_, ?_, ?_⟩
  · show Ideal.span (Set.range ((f.stalkMap y).hom ∘ z)) = _
    rw [Set.range_comp, ← Ideal.map_span, hz, hmax]
  · refine ⟨fun n => σ ⟨n.1, n.2⟩, fun a b hab => ?_, fun n y' hy => ?_⟩
    · have := hσ hab
      exact Subtype.ext (congrArg Subtype.val this)
    · have hy2 := hcol ⟨n.1, n.2⟩ (f y') (f.base.hom.map_specializes hy)
      have e := Scheme.Hom.stalkSpecializes_stalkMap_apply f y' y hy (z (σ ⟨n.1, n.2⟩))
      show f y' ∈ B n.1 ↔ ¬IsUnit (Y.presheaf.stalkSpecializes hy ((f.stalkMap y).hom (z (σ ⟨n.1, n.2⟩))))
      rw [hy2]
      have e' : Y.presheaf.stalkSpecializes hy ((f.stalkMap y).hom (z (σ ⟨n.1, n.2⟩))) =
          (f.stalkMap y').hom (X.presheaf.stalkSpecializes (f.base.hom.map_specializes hy) (z (σ ⟨n.1, n.2⟩))) :=
        e.symm
      rw [e', isUnit_map_iff (f.stalkMap y').hom]
  · obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (a := y) (u := f ⁻¹ᵁ U.1) hxU (f ⁻¹ᵁ U.1).2
    have e : (V : Y.Opens) ≤ f ⁻¹ᵁ U.1 := hVU
    refine ⟨⟨V, hV⟩, (f.appLE U.1 V e).hom g, hyV, ?_, ?_⟩
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.map_mem_nonZeroDivisors_of_flat _ (HasRingHomProperty.appLE (P := @Flat) f inferInstance U ⟨V, hV⟩ e) hg
    · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image I f U ⟨V, hV⟩ e {g} hIU, Set.image_singleton]
  · intro y' hy hs
    exact hsupp (f y') (f.base.hom.map_specializes hy) (_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp hs)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
