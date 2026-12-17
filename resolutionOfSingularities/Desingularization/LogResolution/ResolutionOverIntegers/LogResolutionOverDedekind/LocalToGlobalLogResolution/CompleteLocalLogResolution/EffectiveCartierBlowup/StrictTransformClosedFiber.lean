import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.CompleteLocalLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.BlowupRestrictionIso
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.StalkIdealOpenImmersion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StrictTransformClosedFiber

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupPreimage

theorem support_specIdealSheaf_maximalIdeal (A : Type u) [CommRing A] [IsLocalRing A] :
    ((Desingularization.Blowup.specIdealSheaf (maximalIdeal A)).support : Set (Spec (CommRingCat.of A))) = {closedPoint A} := by
  rw [Desingularization.Blowup.specIdealSheaf_eq_ofIdealTop, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
  have hb : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
    ConcreteCategory.bijective_of_isIso _
  rw [← Ideal.coe_comap, Ideal.comap_map_of_bijective _ hb]
  ext x
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  show _ ↔ x = closedPoint A
  constructor
  · intro h
    exact PrimeSpectrum.ext (le_antisymm (IsLocalRing.le_maximalIdeal x.isPrime.ne_top) h)
  · rintro rfl
    exact le_rfl

theorem isClosed_closedFiber {S : Scheme.{u}} {A : Type u} [CommRing A] [IsLocalRing A]
    (b : S ⟶ Spec (CommRingCat.of A)) : IsClosed (closedFiber b) :=
  ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (maximalIdeal.isMaximal A)).preimage
    b.base.hom.continuous

theorem support_comap_specIdealSheaf_maximalIdeal {S : Scheme.{u}} {A : Type u} [CommRing A] [IsLocalRing A] (b : S ⟶ Spec (CommRingCat.of A)) :
    (((Desingularization.Blowup.specIdealSheaf (maximalIdeal A)).comap b).support : Set S) = closedFiber b := by
  rw [Scheme.IdealSheafData.support_comap]
  show b.base ⁻¹' ((Desingularization.Blowup.specIdealSheaf (maximalIdeal A)).support : Set _) = _
  rw [support_specIdealSheaf_maximalIdeal]
  rfl

theorem exists_blowup_isLocallyGeneratedByNonZeroDivisor_comap : ∀ (l : ℕ) (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] (Z : Set X), Z ≠ Set.univ →
    ∀ (I : Fin l → X.IdealSheafData), (∀ i, ((I i).support : Set X) ⊆ Z) →
      ∃ (K : X.IdealSheafData) (X' : Scheme.{u}) (b : X' ⟶ X), Desingularization.Blowup.IsBlowupAlongIdealSheaf b K ∧ (K.support : Set X) ⊆ Z ∧
        ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((I i).comap b) := by
  intro l
  induction l with
  | zero =>
    intro X _ _ Z _ I _
    obtain ⟨X', b, hb⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X ⊤
    refine ⟨⊤, X', b, hb, ?_, fun i => i.elim0⟩
    intro x hx
    simp at hx
  | succ l ih =>
    intro X _ _ Z hZ I hI
    obtain ⟨K, X₁, b, hb, hKZ, hinv⟩ := ih X Z hZ (fun i => I i.castSucc) (fun i => hI _)
    have hKne : (K.support : Set X) ≠ Set.univ := fun hu => hZ (Set.eq_univ_of_univ_subset (hu ▸ hKZ))
    have : IsIntegral X₁ := (Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X X₁ b K hb hKne).1
    have : IsProper b := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
    have : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian b
    have : CompactSpace X₁ := QuasiCompact.compactSpace_of_compactSpace b
    have : IsNoetherian X₁ := {}
    have := Desingularization.Blowup.blowupIsIsoOffCenter X X₁ b K hb
    have hane : (((I (Fin.last l)).comap b).support : Set X₁) ≠ Set.univ := by
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ Z := by
        by_contra hc
        push Not at hc
        exact hZ (Set.eq_univ_of_forall hc)
      obtain ⟨w, hw⟩ := exists_preimage_of_isIso_restrict b K.support.compl y₀ (fun h' => hy₀ (hKZ h'))
      intro hu
      have hw' : w ∈ (((I (Fin.last l)).comap b).support : Set X₁) := hu ▸ Set.mem_univ w
      rw [Scheme.IdealSheafData.support_comap] at hw'
      have : b.base w ∈ ((I (Fin.last l)).support : Set X) := hw'
      rw [hw] at this
      exact hy₀ (hI _ this)
    obtain ⟨X₂, c, hc⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X₁ ((I (Fin.last l)).comap b)
    have : IsIntegral X₂ := (Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X₁ X₂ c _ hc hane).1
    obtain ⟨K', hK', hK's⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup X X₁ X₂ b c K _ hb hc
    refine ⟨K', X₂, c ≫ b, hK', ?_, ?_⟩
    · intro y hy
      rcases hK's hy with h1 | ⟨w, hw, rfl⟩
      · exact hKZ h1
      · rw [Scheme.IdealSheafData.support_comap] at hw
        exact hI _ hw
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [Scheme.IdealSheafData.comap_comp]
        exact hc.1
      | cast j =>
        rw [Scheme.IdealSheafData.comap_comp]
        exact isLocallyGeneratedByNonZeroDivisor_comap _ (hinv j) c (preimage_nonempty_of_isBlowupAlongIdealSheaf c _ hc hane)

theorem strictTransform_diff_preimage {X' X : Scheme.{u}} (b : X' ⟶ X) (Z D : Set X) (hD : IsClosed D) :
    (strictTransform b Z D : Set X') \ b.base ⁻¹' Z = b.base ⁻¹' (D \ Z) := by
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨closure_minimal (by intro y hy; exact hy.1) (hD.preimage b.base.hom.continuous) h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨subset_closure ⟨h1, h2⟩, h2⟩

theorem closure_strictTransform_diff_preimage {X' X : Scheme.{u}} (b : X' ⟶ X) (Z D : Set X) (hD : IsClosed D) :
    closure ((strictTransform b Z D : Set X') \ b.base ⁻¹' Z) = strictTransform b Z D := by
  rw [strictTransform_diff_preimage b Z D hD]
  rfl

theorem strictTransform_comp {W X' X : Scheme.{u}} (ν : W ⟶ X') (b : X' ⟶ X) (Z D : Set X) (hD : IsClosed D) :
    strictTransform (ν ≫ b) Z D = strictTransform ν (b.base ⁻¹' Z) (strictTransform b Z D : Set X') := by
  apply TopologicalSpace.Closeds.ext
  show closure ((ν ≫ b).base ⁻¹' (D \ Z)) =
    closure (ν.base ⁻¹' ((strictTransform b Z D : Set X') \ b.base ⁻¹' Z))
  rw [strictTransform_diff_preimage b Z D hD]
  rfl

theorem isStrictNormalCrossingsFamilyAt_strictTransforms_of_isIso {X X' : Scheme.{u}} (b : X' ⟶ X) (U : X.Opens) [IsIso (b ∣_ U)] (Z : TopologicalSpace.Closeds X)
    {m : ℕ} (D : Fin m → TopologicalSpace.Closeds X) (x : X') (hxU : b.base x ∈ U) (hx : b.base x ∉ (Z : Set X))
    (hD : IsStrictNormalCrossingsFamilyAt X D (b.base x)) : IsStrictNormalCrossingsFamilyAt X' (strictTransforms b (Z : Set X) D) x := by
  obtain ⟨hreg, n, r, e, hr, hI⟩ := hD
  have hOI : IsOpenImmersion ((b ⁻¹ᵁ U).ι ≫ b) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have hxV : x ∈ b ⁻¹ᵁ U := hxU
  let Wo : X'.Opens := ⟨(b.base ⁻¹' (Z : Set X))ᶜ, (Z.2.preimage b.base.hom.continuous).isOpen_compl⟩
  have hxW : x ∈ Wo := hx
  have hσ : IsIso (b.stalkMap x) := StalkVanishingIdeal.isIso_stalkMap_of_isOpenImmersion_restrict b (b ⁻¹ᵁ U) x hxV
  let eσ := (asIso (b.stalkMap x)).commRingCatIsoToRingEquiv
  have hmem : ∀ j, x ∈ strictTransform b (Z : Set X) (D j : Set X) ↔ b.base x ∈ D j := by
    intro j
    have := congrArg (fun s => x ∈ s) (StalkVanishingIdeal.strictTransform_inter_compl_preimage b Z (D j))
    simp only [eq_iff_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage] at this
    constructor
    · intro h
      exact (this.mp ⟨h, hx⟩).1
    · intro h
      exact (this.mpr ⟨h, hx⟩).1
  have hideal : ∀ j, stalkIdeal (Scheme.IdealSheafData.vanishingIdeal
      (strictTransform b (Z : Set X) (D j : Set X))) x =
      Ideal.map (b.stalkMap x).hom
        (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (D j)) (b.base x)) := fun j =>
    StalkVanishingIdeal.stalkIdeal_vanishingIdeal_of_inter_eq_preimage_inter b (b ⁻¹ᵁ U) (D j) _ Wo (StalkVanishingIdeal.strictTransform_inter_compl_preimage b Z (D j)) x hxV hxW
  refine ⟨isRegular_of_isIso_restrict b U x hxU hreg, n, fun k => (b.stalkMap x).hom (r k),
    ⟨fun j => e ⟨j.1, (hmem j.1).mp j.2⟩, fun a c hac => ?_⟩, ?_, fun j => ?_⟩
  · have := e.injective hac
    exact Subtype.ext (Subtype.mk.inj this)
  · refine ⟨?_, ?_⟩
    · rw [show (Set.range fun k => (b.stalkMap x).hom (r k)) = (b.stalkMap x).hom '' Set.range r from
        (Set.range_comp _ _), ← Ideal.map_span, hr.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal eσ
    · rw [hr.2]
      exact ringKrullDim_eq_of_ringEquiv eσ
  · have := hideal j.1
    rw [hI ⟨j.1, (hmem j.1).mp j.2⟩, Ideal.map_span, Set.image_singleton] at this
    exact this

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StrictTransformClosedFiber
