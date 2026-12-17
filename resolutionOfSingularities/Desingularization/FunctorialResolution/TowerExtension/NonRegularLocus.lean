import Desingularization.FunctorialResolution.TowerExtension.ClosedPointFibres
import Desingularization.FunctorialResolution.LocalizedKernels.KernelsAtPoints
import Desingularization.FunctorialResolution.RegularityOfBlowups.RegularityFromLocalizedKernels
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial Topology TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.TowerExtension

private lemma subset_of_generic_mem_of_quasiSober {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X]
    {S Z : Set X} (hS : IsClosed S) (hZ : IsClosed Z)
    (hg : ∀ ξ ∈ S, (∀ x ∈ S, x ⤳ ξ → x = ξ) → ξ ∈ Z) : S ⊆ Z := by
  intro y hy
  obtain ⟨C, hC, hyC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({⟨y, hy⟩} : Set S)) isIrreducible_singleton.closure
  have hTirr : IsIrreducible (Subtype.val '' C) := hC.1.image _ continuous_subtype_val.continuousOn
  set ξ := hTirr.genericPoint
  have hξ : closure ({ξ} : Set X) = closure (Subtype.val '' C) := hTirr.isGenericPoint_genericPoint_closure
  have hTS : closure (Subtype.val '' C) ⊆ S :=
    closure_minimal (by rintro _ ⟨c, -, rfl⟩; exact c.2) hS
  have hξS : ξ ∈ S := hTS (hξ ▸ subset_closure rfl)
  have hmax : ∀ x ∈ S, x ⤳ ξ → x = ξ := by
    intro x hx hxξ
    have hsub : C ⊆ closure ({⟨x, hx⟩} : Set S) := by
      intro c hc
      rw [← specializes_iff_mem_closure, ← Topology.IsInducing.subtypeVal.specializes_iff]
      have : c.val ∈ closure ({ξ} : Set X) := hξ ▸ subset_closure ⟨c, hc, rfl⟩
      exact hxξ.trans (specializes_iff_mem_closure.mpr this)
    have hxC : (⟨x, hx⟩ : S) ∈ C := hC.2 isIrreducible_singleton.closure hsub (subset_closure rfl)
    have : ξ ⤳ x := specializes_iff_mem_closure.mpr (hξ ▸ subset_closure ⟨_, hxC, rfl⟩)
    exact (hxξ.antisymm this).eq
  have hyT : y ∈ closure ({ξ} : Set X) := hξ ▸ subset_closure ⟨_, hyC (subset_closure rfl), rfl⟩
  exact (specializes_iff_mem_closure.mpr hyT).mem_closed hZ (hg ξ hξS hmax)

lemma subset_of_generic_mem {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X] [T0Space X]
    {S Z : Set X} (hS : IsClosed S) (hZ : IsClosed Z)
    (hg : ∀ ξ ∈ S, (∀ x ∈ S, x ⤳ ξ → x = ξ) → ξ ∈ Z) : S ⊆ Z := by
  exact subset_of_generic_mem_of_quasiSober hS hZ hg

lemma mem_image_support_comap_iso {Y Y' X : Scheme.{u}} (e : Y' ≅ Y) (q : Y ⟶ X) (I : Y.IdealSheafData) {x : X}
    (hx : x ∈ q '' (I.support : Set Y)) : x ∈ (e.hom ≫ q) '' ((I.comap e.hom).support : Set Y') := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨e.inv y, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.support_comap]
    simpa using hy
  · rw [← Scheme.Hom.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

noncomputable section

variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {j : ℕ} (R : FunctorialBlowupTower k j)
  (J : LocalCenterChoice R)

lemma nonRegularLocus_subset_singularImage (V : Desingularization.Functorial.Variety k) [IsIso ((R.T V).toBase j)] : Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme ⊆ R.singularImage V := by
  intro x hx
  have hx' : ((R.T V).toBase j) (inv ((R.T V).toBase j) x) = x := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  refine ⟨inv ((R.T V).toBase j) x, fun hreg => hx ?_, hx'⟩
  have := (Desingularization.FunctorialResolution.RegularityOfBlowups.regular_iff_of_isIso_stalkMap
    ((R.T V).toBase j) (inv ((R.T V).toBase j) x)).mpr hreg
  rwa [hx'] at this

private lemma isLocallyGeneratedByNonZeroDivisor_top (X : Scheme.{u}) :
    IsLocallyGeneratedByNonZeroDivisor (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hU, hxU, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨⟨U, hU⟩, 1, hxU, one_mem _, by simp⟩

private lemma isBlowupAlong_id_top (X : Scheme.{u}) : IsBlowupAlong (𝟙 X) (⊤ : X.IdealSheafData) := by
  refine ⟨by rw [Scheme.IdealSheafData.comap_top]; exact isLocallyGeneratedByNonZeroDivisor_top X, ?_⟩
  intro W g _
  exact ⟨g, Category.comp_id g, fun h hh => by simpa using hh⟩

include p in
lemma generic_mem_image_gluedCenter (hC : J.IsCanonical) (hOK : J.IsAdmissible) (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) (h : R.IsGenericSingularPoint V ξ) :
    ξ ∈ (R.T V).toBase j '' ((globalCenter R J V).support : Set ((R.T V).stage j)) := by
  obtain ⟨hsupp, B, π, hπ, hreg⟩ := hOK V ξ h
  have hne : ((J V ξ h).support : Set (R.localScheme V ξ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : J V ξ h = ⊤ :=
      (Scheme.IdealSheafData.support_eq_bot_iff _).mp (SetLike.ext' (by simpa using hemp))
    obtain ⟨w, hw, hwξ⟩ := h.1
    apply hw
    refine Desingularization.FunctorialResolution.RegularityOfBlowups.regular_of_localized_blowup
      ((R.T V).toBase j) ξ (𝟙 _) ⊤ (isBlowupAlong_id_top _) π ?_ hreg w (by simpa using hwξ)
    rw [Scheme.IdealSheafData.comap_top]
    exact htop ▸ hπ
  obtain ⟨q, hq⟩ := hne
  rw [← Scheme.IdealSheafData.range_subschemeι] at hq
  obtain ⟨q', rfl⟩ := hq
  refine ⟨pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ) ((J V ξ h).subschemeι q'), ?_, ?_⟩
  · have hle : globalCenter R J V ≤
        Scheme.Hom.ker ((J V ξ h).subschemeι ≫ pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ)) :=
      iInf_le (ι := {ξ' // R.IsGenericSingularPoint V ξ'}) (fun ξ' => Scheme.Hom.ker
        ((J V ξ'.1 ξ'.2).subschemeι ≫ pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ'.1))) ⟨ξ, h⟩
    have hmem : pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ) ((J V ξ h).subschemeι q') ∈
        ((Scheme.Hom.ker ((J V ξ h).subschemeι ≫
          pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ))).support : Set _) :=
      Scheme.Hom.range_subset_ker_support _ ⟨q', Scheme.Hom.comp_apply _ _ _⟩
    exact Scheme.IdealSheafData.support_antitone hle hmem
  · exact Desingularization.FunctorialResolution.RegularityOfBlowups.fiber_eq_of_closed_support _ ξ _ hsupp q'

include p in
lemma nonRegularLocus_subset_image_of_eq_zero (hC : J.IsCanonical) (hOK : J.IsAdmissible) (hj : j = 0) (V : Desingularization.Functorial.Variety k) :
    Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme ⊆ (R.T V).toBase j '' ((globalCenter R J V).support : Set ((R.T V).stage j)) := by
  have : IsIso ((R.T V).toBase j) := by subst hj; exact (R.T V).isIso_toBase_zero
  have hsing := nonRegularLocus_subset_singularImage R V
  refine subset_of_generic_mem_of_quasiSober (isClosed_nonRegularLocus V)
    (((R.T V).toBase j).isClosedEmbedding.isClosedMap _ (globalCenter R J V).support.isClosed) ?_
  intro ξ hξ hmax
  exact generic_mem_image_gluedCenter p R J hC hOK V ξ
    ⟨hsing hξ, fun x hx hxξ => hmax x (singularImage_subset_nonRegularLocus R V hx) hxξ⟩

include p in
lemma nonRegularLocus_subset_extendedTower_image (hC : J.IsCanonical) (hOK : J.IsAdmissible) (V : Desingularization.Functorial.Variety k) :
    Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme ⊆ (extendedTower R J V).toBase 0 '' (((extendedTower R J V).center 0).support : Set ((extendedTower R J V).stage 0)) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [extendedTower_structureMap_of_le V (le_refl 0), extendedTower_center_self V]
    intro x hx
    exact mem_image_support_comap_iso _ _ _ (nonRegularLocus_subset_image_of_eq_zero p R J hC hOK rfl V hx)
  · rw [extendedTower_structureMap_of_le V (Nat.zero_le j), extendedTower_center_of_lt V hj]
    intro x hx
    exact mem_image_support_comap_iso _ _ _ (R.covers V hj hx)

end

end Desingularization.FunctorialResolution.TowerExtension
