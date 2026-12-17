import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.SeparatingBlowupPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.StalkIdealOpenImmersion
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace SncFamilyStalkEquiv

theorem isStrictNormalCrossingsFamilyAt_of_ringEquiv_stalk {X W : Scheme.{u}} {q : ℕ} (L : Fin q → Closeds X) (L' : Fin q → Closeds W) (x : X) (w : W)
    (σ : X.presheaf.stalk x ≃+* W.presheaf.stalk w) (hmem : ∀ i, w ∈ L' i ↔ x ∈ L i)
    (hid : ∀ i, stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L' i)) w =
      Ideal.map (σ : X.presheaf.stalk x →+* W.presheaf.stalk w) (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L i)) x))
    (h : IsStrictNormalCrossingsFamilyAt X L x) : IsStrictNormalCrossingsFamilyAt W L' w := by
  obtain ⟨hreg, n, r, e, hr, hI⟩ := h
  refine ⟨IsRegularLocalRing.of_ringEquiv σ, n, fun k => σ (r k),
    ⟨fun j => e ⟨j.1, (hmem j.1).mp j.2⟩, fun a c hac => ?_⟩,
    DisjointUnionCover.isRegularParameterSystem_map_ringEquiv σ n r hr, fun j => ?_⟩
  · have hinj := e.injective hac
    exact Subtype.ext (Subtype.mk.inj hinj)
  · rw [hid j.1, hI ⟨j.1, (hmem j.1).mp j.2⟩, Ideal.map_span, Set.image_singleton]
    rfl

end SncFamilyStalkEquiv

theorem isStrictNormalCrossingsFamilyAt_iff_of_isIso_over : IsStrictNormalCrossingsFamilyAtIffOfIsIsoOver.{u} := by
  intro W X b U₀ hiso q L L' hL w hw
  have hOI : IsOpenImmersion ((b ⁻¹ᵁ U₀).ι ≫ b) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have hwV : w ∈ b ⁻¹ᵁ U₀ := hw
  have hσ : IsIso (b.stalkMap w) := StalkVanishingIdeal.isIso_stalkMap_of_isOpenImmersion_restrict b (b ⁻¹ᵁ U₀) w hwV
  let σ : X.presheaf.stalk (b.base w) ≃+* W.presheaf.stalk w := (asIso (b.stalkMap w)).commRingCatIsoToRingEquiv
  have hL2 : ∀ i, (L' i : Set W) ∩ (b ⁻¹ᵁ U₀ : W.Opens) = b.base ⁻¹' (L i : Set X) ∩ (b ⁻¹ᵁ U₀ : W.Opens) := by
    intro i
    have hi := hL i
    rw [Set.preimage_inter] at hi
    exact hi
  have hmem : ∀ i, w ∈ L' i ↔ b.base w ∈ L i := by
    intro i
    have hi := congrArg (fun s : Set W => w ∈ s) (hL2 i)
    simp only [eq_iff_iff, Set.mem_inter_iff, Set.mem_preimage] at hi
    constructor
    · intro h
      exact (hi.mp ⟨h, hwV⟩).1
    · intro h
      exact (hi.mpr ⟨h, hwV⟩).1
  have hid : ∀ i, stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L' i)) w =
      Ideal.map (σ : X.presheaf.stalk (b.base w) →+* W.presheaf.stalk w)
        (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L i)) (b.base w)) := fun i =>
    StalkVanishingIdeal.stalkIdeal_vanishingIdeal_of_inter_eq_preimage_inter b (b ⁻¹ᵁ U₀) (L i) (L' i) (b ⁻¹ᵁ U₀) (hL2 i) w hwV hwV
  refine ⟨SncFamilyStalkEquiv.isStrictNormalCrossingsFamilyAt_of_ringEquiv_stalk L L' (b.base w) w σ hmem hid,
    SncFamilyStalkEquiv.isStrictNormalCrossingsFamilyAt_of_ringEquiv_stalk L' L w (b.base w) σ.symm (fun i => (hmem i).symm) fun i => ?_⟩
  rw [hid i, Ideal.map_map]
  have hcomp : (σ.symm : W.presheaf.stalk w →+* X.presheaf.stalk (b.base w)).comp
      (σ : X.presheaf.stalk (b.base w) →+* W.presheaf.stalk w) = RingHom.id _ := by
    ext a
    simp
  rw [hcomp, Ideal.map_id]

theorem strictTransform_comp_of_isIso_over : StrictTransformCompOfIsIsoOver.{u} := by
  intro X X₁ W b c Z _ m D
  funext i
  apply TopologicalSpace.Closeds.ext
  show closure (c.base ⁻¹' (closure (b.base ⁻¹' ((D i : Set X) \ Z)) \ b.base ⁻¹' (Z : Set X))) =
    closure ((c ≫ b).base ⁻¹' ((D i : Set X) \ Z))
  have h : closure (b.base ⁻¹' ((D i : Set X) \ Z)) \ b.base ⁻¹' (Z : Set X) = b.base ⁻¹' ((D i : Set X) \ Z) := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨closure_minimal (by intro y hy; exact hy.1) ((D i).2.preimage b.base.hom.continuous) h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨subset_closure ⟨h1, h2⟩, h2⟩
  rw [h]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
