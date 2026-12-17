import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.SeparatingBlowupPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace SeparatingBlowupCenter

theorem stalkIdeal_eq_hironakaStalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  unfold stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
  exact iSup_subtype'

theorem stalkIdeal_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    stalkIdeal (I * J) x = stalkIdeal I x * stalkIdeal J x := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, stalkIdeal_eq_hironakaStalkIdeal, stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_mul]

theorem stalkIdeal_top {X : Scheme.{u}} (x : X) : stalkIdeal (⊤ : X.IdealSheafData) x = ⊤ := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_top]

theorem mem_support_iff_stalkIdeal_ne_top {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : x ∈ I.support ↔ stalkIdeal I x ≠ ⊤ := by
  rw [stalkIdeal_eq_hironakaStalkIdeal]
  exact Desingularization.LogResolution.CharZeroEmbeddedResolution.mem_support_iff_stalkIdeal_ne_top I x

theorem stalkIdeal_eq_top_of_not_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) (h : x ∉ I.support) : stalkIdeal I x = ⊤ := by
  by_contra hc
  exact h ((mem_support_iff_stalkIdeal_ne_top I x).2 hc)

theorem stalkIdeal_prod {X : Scheme.{u}} {ι : Type} (S : Finset ι) (P : ι → X.IdealSheafData) (x : X) :
    stalkIdeal (∏ j ∈ S, P j) x = ∏ j ∈ S, stalkIdeal (P j) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top]
    exact stalkIdeal_top x
  | insert j0 S h ih => rw [Finset.prod_insert h, Finset.prod_insert h, stalkIdeal_mul, ih]

theorem isPrincipal_mul {R : Type u} [CommRing R] {I J : Ideal R} (hI : I.IsPrincipal) (hJ : J.IsPrincipal) :
    (I * J).IsPrincipal := by
  obtain ⟨a, rfl⟩ := hI
  obtain ⟨b, rfl⟩ := hJ
  refine ⟨a * b, ?_⟩
  rw [Ideal.submodule_span_eq, Ideal.submodule_span_eq, Ideal.submodule_span_eq,
    Ideal.span_singleton_mul_span_singleton]

theorem isPrincipal_top {R : Type u} [CommRing R] : (⊤ : Ideal R).IsPrincipal :=
  ⟨1, by rw [Ideal.submodule_span_eq, Ideal.span_singleton_one]⟩

theorem isPrincipal_prod {R : Type u} [CommRing R] {ι : Type} (S : Finset ι) (I : ι → Ideal R)
    (h : ∀ j, (I j).IsPrincipal) : (∏ j ∈ S, I j).IsPrincipal := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact isPrincipal_top
  | insert j0 S h0 ih =>
    rw [Finset.prod_insert h0]
    exact isPrincipal_mul (h j0) ih

theorem support_prod_subset {X : Scheme.{u}} {ι : Type} (S : Finset ι) (P : ι → X.IdealSheafData) (Z : Set X)
    (h : ∀ j, ((P j).support : Set X) ⊆ Z) : ((∏ j ∈ S, P j).support : Set X) ⊆ Z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    intro x hx
    have : (1 : X.IdealSheafData) = ⊤ := rfl
    rw [this, Scheme.IdealSheafData.support_top] at hx
    exact hx.elim
  | insert j0 S h0 ih =>
    rw [Finset.prod_insert h0, Scheme.IdealSheafData.support_mul]
    rintro x (hx | hx)
    · exact h j0 hx
    · exact ih hx

theorem support_vanishingIdeal_sup {X : Scheme.{u}} (C C' : Closeds X) :
    ((Scheme.IdealSheafData.vanishingIdeal C ⊔ Scheme.IdealSheafData.vanishingIdeal C').support : Set X) = (C : Set X) ∩ C' := by
  rw [Scheme.IdealSheafData.support_sup]
  rfl

theorem support_ne_univ_of_ne_bot {X : Scheme.{u}} [IsReduced X] (P : X.IdealSheafData) (hP : P ≠ ⊥) : (P.support : Set X) ≠ Set.univ := by
  intro h
  exact hP (Scheme.IdealSheafData.support_eq_top_iff.1 (Closeds.ext h))

theorem ne_bot_of_support_ne_univ {X : Scheme.{u}} (J : X.IdealSheafData) (h : (J.support : Set X) ≠ Set.univ) : J ≠ ⊥ := by
  rintro rfl
  apply h
  rw [Scheme.IdealSheafData.support_bot]
  rfl

theorem isNoetherian_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsNoetherian Y] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

theorem isOpenImmersion_of_isIso_restrict {W X : Scheme.{u}} (b : W ⟶ X) (U : X.Opens) (h : IsIso (b ∣_ U)) :
    IsOpenImmersion ((b ⁻¹ᵁ U).ι ≫ b) := by
  rw [← morphismRestrict_ι]
  infer_instance

theorem isOpen_image_of_isIso_restrict {W X : Scheme.{u}} (b : W ⟶ X) (U : X.Opens) (h : IsIso (b ∣_ U)) (N : Set W) (hN : IsOpen N)
    (hNU : N ⊆ b.base ⁻¹' U) : IsOpen (b.base '' N) := by
  have hi := isOpenImmersion_of_isIso_restrict b U h
  have h1 : b.base '' N = ((b ⁻¹ᵁ U).ι ≫ b).base '' ((b ⁻¹ᵁ U).ι.base ⁻¹' N) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hNU hw⟩, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(b ⁻¹ᵁ U).ι.base w, hw, rfl⟩
  rw [h1]
  exact ((b ⁻¹ᵁ U).ι ≫ b).isOpenEmbedding.isOpenMap _ (hN.preimage (b ⁻¹ᵁ U).ι.continuous)

theorem strictTransform_inter_preimage_compl {W X : Scheme.{u}} (b : W ⟶ X) (Z : Set X) (D : Closeds X) :
    (strictTransform b Z (D : Set X) : Set W) ∩ b.base ⁻¹' Zᶜ = b.base ⁻¹' ((D : Set X) ∩ Zᶜ) := by
  apply Set.Subset.antisymm
  · rintro w ⟨hw, hz⟩
    refine ⟨?_, hz⟩
    have hcl : IsClosed (b.base ⁻¹' (D : Set X)) := D.2.preimage b.continuous
    exact (closure_minimal (Set.preimage_mono Set.sdiff_subset) hcl) hw
  · rintro w ⟨hw, hz⟩
    exact ⟨subset_closure ⟨hw, hz⟩, hz⟩

theorem strictTransform_inter_preimage_of_isIso_restrict {W X : Scheme.{u}} (b : W ⟶ X) (U : X.Opens) (h : IsIso (b ∣_ U)) (Z : Set X) (D : Closeds X)
    (hD : closure ((D : Set X) \ Z) = D) :
    (strictTransform b Z (D : Set X) : Set W) ∩ b.base ⁻¹' U = b.base ⁻¹' ((D : Set X) ∩ U) := by
  apply Set.Subset.antisymm
  · rintro w ⟨hw, hz⟩
    refine ⟨?_, hz⟩
    have hcl : IsClosed (b.base ⁻¹' (D : Set X)) := D.2.preimage b.continuous
    exact (closure_minimal (Set.preimage_mono Set.sdiff_subset) hcl) hw
  · rintro w ⟨hw, hz⟩
    refine ⟨?_, hz⟩
    show w ∈ closure (b.base ⁻¹' ((D : Set X) \ Z))
    rw [mem_closure_iff]
    intro N hN hwN
    have hop : IsOpen (b.base '' (N ∩ b.base ⁻¹' U)) :=
      isOpen_image_of_isIso_restrict b U h _ (hN.inter (U.2.preimage b.continuous)) Set.inter_subset_right
    have hw' : b.base w ∈ closure ((D : Set X) \ Z) := by rw [hD]; exact hw
    obtain ⟨y, ⟨w', ⟨hw'N, _⟩, rfl⟩, hy⟩ := mem_closure_iff.1 hw' _ hop ⟨w, ⟨hwN, hz⟩, rfl⟩
    exact ⟨w', hw'N, hy⟩

theorem map_genericPoint_of_isIso_restrict {W X : Scheme.{u}} [IsIntegral W] [IsIntegral X] (b : W ⟶ X) (U : X.Opens) (h : IsIso (b ∣_ U))
    (hne : (U : Set X).Nonempty) : b.base (genericPoint W) = genericPoint X := by
  have hi := isOpenImmersion_of_isIso_restrict b U h
  obtain ⟨x, hx⟩ := hne
  have hn : Nonempty (b ⁻¹ᵁ U) := ⟨(inv (b ∣_ U)).base ⟨x, hx⟩⟩
  have h1 := genericPoint_eq_of_isOpenImmersion ((b ⁻¹ᵁ U).ι ≫ b)
  have h2 := genericPoint_eq_of_isOpenImmersion (b ⁻¹ᵁ U).ι
  rw [← h1, ← h2]
  rfl

theorem exists_mem_preimage_of_isIso_restrict {W X : Scheme.{u}} (b : W ⟶ X) (U : X.Opens) (h : IsIso (b ∣_ U)) (hne : (U : Set X).Nonempty) :
    ∃ w : W, b.base w ∈ U := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨((inv (b ∣_ U)).base ⟨x, hx⟩).1, ((inv (b ∣_ U)).base ⟨x, hx⟩).2⟩

theorem closure_strictTransform_diff_preimage {W X : Scheme.{u}} (b : W ⟶ X) (Z D : Set X) :
    closure ((strictTransform b Z D : Set W) \ b.base ⁻¹' Z) = strictTransform b Z D := by
  apply Set.Subset.antisymm
  · exact closure_minimal Set.sdiff_subset (strictTransform b Z D).2
  · apply closure_mono
    intro w hw
    exact ⟨subset_closure hw, hw.2⟩

def supportCompl {X : Scheme.{u}} (P : X.IdealSheafData) : X.Opens := ⟨((P.support : Closeds X) : Set X)ᶜ, P.support.2.isOpen_compl⟩

theorem isIntegral_and_dominant_of_isBlowupAlongIdealSheaf (hB : ExistsBlowupIsEffectiveCartier.{u}) {X W : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (J : X.IdealSheafData) (hJ : J ≠ ⊥)
    (ν : W ⟶ X) (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J) : ∃ _ : IsIntegral W, ν.base (genericPoint W) = genericPoint X := by
  obtain ⟨W', b', hW', hb', -, -, -, -, hiso⟩ := hB X J hJ
  obtain ⟨e, he⟩ := h.exists_iso hb'
  have hW : IsIntegral W := IsIntegral.of_isIso e.inv
  refine ⟨hW, ?_⟩
  have hi : IsIso (b' ∣_ supportCompl J) := by
    apply hiso
    intro x hx
    rw [stalkIdeal_eq_top_of_not_mem_support J x hx]
    exact isPrincipal_top
  have hne : (supportCompl J : Set X).Nonempty := by
    by_contra hc
    apply support_ne_univ_of_ne_bot J hJ
    rw [Set.not_nonempty_iff_eq_empty] at hc
    exact Set.compl_empty_iff.1 hc
  have h1 := map_genericPoint_of_isIso_restrict b' (supportCompl J) hi hne
  have h2 := genericPoint_eq_of_isOpenImmersion e.hom
  rw [← he, ← h1, ← h2]
  rfl

end SeparatingBlowupCenter

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
