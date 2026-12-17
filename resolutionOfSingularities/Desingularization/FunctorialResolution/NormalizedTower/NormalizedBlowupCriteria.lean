import Desingularization.FunctorialResolution.Ingredients.NormalizedTowerCenters
import Desingularization.FunctorialResolution.KernelsUnderFlatBaseChangeQuasiCompact
import Desingularization.FunctorialResolution.Composition.DensityUnderComposition
import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution

namespace Ingredients

def IsNormalization {X N : Scheme.{u}} (ν : N ⟶ X) : Prop :=
  IsFinite ν ∧ IsNormalScheme N ∧
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (ν ∣_ U) ∧ Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N)

def NormalizationExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of k)),
    IsReduced X → LocallyOfFiniteType s → QuasiCompact s → ∃ (N : Scheme.{u}) (ν : N ⟶ X), IsNormalization ν

def NormalizedBlowupExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of k)),
    IsReduced X → LocallyOfFiniteType s → QuasiCompact s → ∀ I : X.IdealSheafData,
    IsNowhereDense (I.support : Set X) → ∃ (W : Scheme.{u}) (π : W ⟶ X), IsNormalizedBlowup π I

def NormalizationUnique : Prop :=
  ∀ (X N₁ N₂ : Scheme.{u}) [IsLocallyNoetherian X] [IsReduced X] (ν₁ : N₁ ⟶ X) (ν₂ : N₂ ⟶ X),
    IsNormalization ν₁ → IsNormalization ν₂ → ∃ e : N₁ ≅ N₂, e.hom ≫ ν₂ = ν₁

def NormalizedBlowupOfNormalization : Prop :=
  ∀ (X X' N W₂ : Scheme.{u}) [IsLocallyNoetherian X] [IsReduced X] (ν : N ⟶ X) (c : X.IdealSheafData)
    (b : X' ⟶ X) (π₂ : W₂ ⟶ N), IsNormalization ν → IsNowhereDense (c.support : Set X) → Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b c →
    IsNormalizedBlowup π₂ (c.comap ν) → ∃ ν' : W₂ ⟶ X', ν' ≫ b = π₂ ≫ ν ∧ IsNormalization ν'

end Ingredients

namespace NormalizedTower

open Ingredients

theorem map_comap_of_flat {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [Flat g] (I : X.IdealSheafData) :
    (I.map f).comap g = (I.comap g').map f' := by
  have h1 := Desingularization.FunctorialResolution.ker_flat_base_change_qcqs _ _ _ (I.subschemeι ≫ f) g
  have hA : IsPullback (pullback.snd g' I.subschemeι) (pullback.fst g' I.subschemeι) I.subschemeι g' :=
    (IsPullback.of_hasPullback g' I.subschemeι).flip
  have hP := hA.paste_vert h
  show (I.subschemeι ≫ f).ker.comap g = ((I.comap g').subschemeι ≫ f').ker
  rw [h1, ← Scheme.Hom.ker_comp_of_isIso hP.isoPullback.hom, hP.isoPullback_hom_snd,
    ← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc,
    Scheme.Hom.ker_comp_of_isIso (I.comapIso g').hom]

theorem map_comap_of_iso {X Y N : Scheme.{u}} (e : N ≅ X) (f : X ⟶ Y) (I : X.IdealSheafData) :
    (I.comap e.hom).map (e.hom ≫ f) = I.map f := by
  rw [Scheme.IdealSheafData.map_comp]
  congr 1
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_map_comap _ _)
  have h := Scheme.IdealSheafData.comap_mono e.inv
    (Scheme.IdealSheafData.comap_map_le (I.comap e.hom) e.hom)
  simp only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id] at h
  exact h

theorem isNormalScheme_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (h : IsNormalScheme Y) : IsNormalScheme X := by
  intro x
  obtain ⟨h1, h2⟩ := h (e.hom x)
  let φ : Y.presheaf.stalk (e.hom x) ≃+* X.presheaf.stalk x :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨φ.symm.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv φ⟩

theorem isNormalization_iso_comp {X N N' : Scheme.{u}} (e : N' ≅ N) {ν : N ⟶ X} (h : IsNormalization ν) : IsNormalization (e.hom ≫ ν) := by
  obtain ⟨hf, hn, U, hUd, hUi, hUp⟩ := h
  refine ⟨inferInstance, isNormalScheme_of_iso e hn, U, hUd, ?_, ?_⟩
  · have := hUi
    have : IsIso (e.hom ∣_ (ν ⁻¹ᵁ U)) := inferInstance
    have h2 : IsIso (e.hom ∣_ (ν ⁻¹ᵁ U) ≫ ν ∣_ U) := inferInstance
    rwa [← morphismRestrict_comp] at h2
  · exact hUp.preimage e.hom.isOpenEmbedding.isOpenMap

theorem isNormalizedBlowup_iff {S W : Scheme.{u}} (π : W ⟶ S) (I : S.IdealSheafData) :
    IsNormalizedBlowup π I ↔ ∃ (B : Scheme.{u}) (b : B ⟶ S) (ν : W ⟶ B), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b I ∧ ν ≫ b = π ∧ IsNormalization ν := by
  constructor
  · rintro ⟨B, b, ν, hb, he, hf, hn, hU⟩; exact ⟨B, b, ν, hb, he, hf, hn, hU⟩
  · rintro ⟨B, b, ν, hb, he, hf, hn, hU⟩; exact ⟨B, b, ν, hb, he, hf, hn, hU⟩

theorem isNormalizedBlowup_iso_comp {S W W' : Scheme.{u}} (e : W' ≅ W) {π : W ⟶ S} {I : S.IdealSheafData} (h : IsNormalizedBlowup π I) :
    IsNormalizedBlowup (e.hom ≫ π) I := by
  obtain ⟨B, b, ν, hb, rfl, hν⟩ := (isNormalizedBlowup_iff π I).1 h
  exact (isNormalizedBlowup_iff _ I).2 ⟨B, b, e.hom ≫ ν, hb, Category.assoc _ _ _, isNormalization_iso_comp e hν⟩

theorem isNormalizedBlowup_of_isNormalization {S B W : Scheme.{u}} {b : B ⟶ S} {I : S.IdealSheafData} (hb : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b I)
    {ν : W ⟶ B} (hν : IsNormalization ν) : IsNormalizedBlowup (ν ≫ b) I :=
  (isNormalizedBlowup_iff _ I).2 ⟨B, b, ν, hb, rfl, hν⟩

theorem isNowhereDense_preimage_of_isIso_restrict {X N : Scheme.{u}} (ν : N ⟶ X) (U : X.Opens) [IsIso (ν ∣_ U)]
    (hpre : Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N)) {Z : Set X} (hZ : IsClosed Z) (hZn : IsNowhereDense Z) :
    IsNowhereDense (ν.base ⁻¹' Z) := by
  have hZ' : IsClosed (ν.base ⁻¹' Z) := hZ.preimage ν.continuous
  rw [hZ'.isNowhereDense_iff]
  rw [hZ.isNowhereDense_iff] at hZn
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨y, hyO, hyU⟩ := hpre.inter_open_nonempty (interior (ν.base ⁻¹' Z)) isOpen_interior ⟨x, hx⟩
  have hP : IsOpen (interior (ν.base ⁻¹' Z) ∩ (ν ⁻¹ᵁ U : Set N)) := isOpen_interior.inter (ν ⁻¹ᵁ U).2
  have himg := Composition.isOpen_image_of_isIso_restrict ν U hP Set.inter_subset_right
  have hsub : ν.base '' (interior (ν.base ⁻¹' Z) ∩ (ν ⁻¹ᵁ U : Set N)) ⊆ interior Z := by
    refine interior_maximal (s := Z) ?_ himg
    rintro _ ⟨z, hz, rfl⟩
    exact interior_subset (s := ν.base ⁻¹' Z) hz.1
  rw [hZn] at hsub
  exact hsub ⟨y, ⟨hyO, hyU⟩, rfl⟩

theorem surjective_of_isNormalization {X N : Scheme.{u}} {ν : N ⟶ X} (h : IsNormalization ν) : Function.Surjective ν.base := by
  obtain ⟨hf, -, U, hUd, hUi, -⟩ := h
  have hcl : IsClosed (Set.range ν.base) := ν.isClosedMap.isClosed_range
  have hsub : (U : Set X) ⊆ Set.range ν.base := fun y hy => by
    obtain ⟨x, -, hx⟩ := Composition.exists_preimage_of_isIso_restrict ν U hy
    exact ⟨x, hx⟩
  intro y
  have : closure (U : Set X) ⊆ Set.range ν.base := closure_minimal hsub hcl
  exact this (hUd.closure_eq ▸ Set.mem_univ y)

end NormalizedTower

end Desingularization.FunctorialResolution
