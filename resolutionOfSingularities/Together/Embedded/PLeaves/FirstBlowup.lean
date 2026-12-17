import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.SingularLocus
import Together.Embedded.PLeaves
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

theorem interior_support_eq_empty_of_isEffectiveCartier' {Y : Scheme.{u}} {D : Y.IdealSheafData}
    (hD : IsEffectiveCartier D) : interior (D.support : Set Y) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨U, g, hyU, hg, hDU⟩ := hD y
  obtain ⟨h, hhle, hyh⟩ := U.2.exists_basicOpen_le
    (V := ⟨interior (D.support : Set Y), isOpen_interior⟩) ⟨y, hy⟩ hyU
  have hbot : Y.basicOpen (h * g) = ⊥ := by
    refine le_bot_iff.mp fun z hz => ?_
    rw [Scheme.basicOpen_mul] at hz
    obtain ⟨hzh, hzg⟩ := hz
    have hzs : z ∈ D.support := interior_subset (hhle hzh)
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) (Y.basicOpen_le h hzh),
      Scheme.mem_zeroLocus_iff] at hzs
    exact hzs g (by rw [hDU]; exact Ideal.subset_span rfl) hzg
  obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact U.2.isCompact (h * g)).mpr hbot
  rw [mul_pow] at hn
  have hhn : h ^ n = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hg n)).mp hn
  have : Y.basicOpen h = ⊥ := Y.basicOpen_eq_bot_of_isNilpotent U.1 h ⟨n, hhn⟩
  rw [this] at hyh
  exact hyh

theorem firstBlowupBoundary_aux {X X₁ : Scheme.{u}} (π₁ : X₁ ⟶ X) (I : X.IdealSheafData)
    (E B : TopologicalSpace.Closeds X) (hR : IsReduced X) (hπ : IsBlowup π₁ I)
    (hE : interior (E : Set X) = ∅)
    (hB : (B : Set X) = (I.support : Set X) ∪ (E : Set X) ∪ singularLocus X) :
    interior (π₁.base ⁻¹' (B : Set X)) = ∅ := by
  have hSing : interior (singularLocus X) = ∅ := @interior_singularLocus X hR
  let U : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  have : IsIso (π₁ ∣_ U) := isIso_morphismRestrict_of_isBlowup hπ U (fun x hx => hx)
  have hopen : IsOpenMap ((π₁ ⁻¹ᵁ U).ι ≫ π₁).base := by
    rw [← morphismRestrict_ι]
    exact ((π₁ ∣_ U) ≫ U.ι).isOpenEmbedding.isOpenMap
  have h1 : interior (π₁.base ⁻¹' (B : Set X)) ⊆ π₁.base ⁻¹' (I.support : Set X) := by
    intro z hz
    by_contra hzU
    let O : Set (π₁ ⁻¹ᵁ U) := (π₁ ⁻¹ᵁ U).ι.base ⁻¹' interior (π₁.base ⁻¹' (B : Set X))
    have hO : IsOpen O := isOpen_interior.preimage (π₁ ⁻¹ᵁ U).ι.continuous
    have hsub : ((π₁ ⁻¹ᵁ U).ι ≫ π₁).base '' O ⊆ (E : Set X) ∪ singularLocus X := by
      rintro _ ⟨w, hw, rfl⟩
      have hwB : π₁.base w.1 ∈ (B : Set X) := interior_subset (s := π₁.base ⁻¹' (B : Set X)) hw
      have hwU : π₁.base w.1 ∉ (I.support : Set X) := w.2
      rw [hB] at hwB
      change π₁.base w.1 ∈ _
      rcases hwB with (h | h) | h
      · exact absurd h hwU
      · exact Or.inl h
      · exact Or.inr h
    have hint := interior_maximal hsub (hopen O hO)
    rw [interior_union_isClosed_of_interior_empty E.isClosed hSing, hE] at hint
    exact hint ⟨⟨z, hzU⟩, hz, rfl⟩
  have h2 : interior ((I.comap π₁).support : Set X₁) = ∅ :=
    interior_support_eq_empty_of_isEffectiveCartier' hπ.1
  rw [Scheme.IdealSheafData.support_comap] at h2
  exact Set.eq_empty_of_subset_empty
    (h2 ▸ interior_maximal h1 isOpen_interior)

theorem isRegularLocalRing_stalk_iff_of_isBlowup_of_notMem {X X₁ : Scheme.{u}} {π₁ : X₁ ⟶ X}
    {I : X.IdealSheafData} (hπ : IsBlowup π₁ I) (x : X₁) (hx : π₁.base x ∉ (I.support : Set X)) :
    IsRegularLocalRing (X₁.presheaf.stalk x) ↔ IsRegularLocalRing (X.presheaf.stalk (π₁.base x)) := by
  let U : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  have : IsIso (π₁ ∣_ U) := isIso_morphismRestrict_of_isBlowup hπ U (fun x hx => hx)
  have hoi : IsOpenImmersion ((π₁ ⁻¹ᵁ U).ι ≫ π₁) := by
    rw [← morphismRestrict_ι]; infer_instance
  let w : (π₁ ⁻¹ᵁ U).toScheme := ⟨x, hx⟩
  have h1 : IsIso (((π₁ ⁻¹ᵁ U).ι ≫ π₁).stalkMap w) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at h1
  have h3 : IsIso ((π₁ ⁻¹ᵁ U).ι.stalkMap w) := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (π₁ ⁻¹ᵁ U).ι)).2 w
  have h2 : IsIso (π₁.stalkMap ((π₁ ⁻¹ᵁ U).ι w)) := @IsIso.of_isIso_comp_right _ _ _ _ _
    (π₁.stalkMap ((π₁ ⁻¹ᵁ U).ι w)) ((π₁ ⁻¹ᵁ U).ι.stalkMap w) h3 h1
  let e := (asIso (π₁.stalkMap ((π₁ ⁻¹ᵁ U).ι w))).commRingCatIsoToRingEquiv
  constructor
  · intro h
    have : IsRegularLocalRing (X₁.presheaf.stalk ((π₁ ⁻¹ᵁ U).ι w)) := h
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · intro h
    have : IsRegularLocalRing (X.presheaf.stalk (π₁.base ((π₁ ⁻¹ᵁ U).ι w))) := h
    exact IsRegularLocalRing.of_ringEquiv e

theorem firstBlowupBoundary : FirstBlowupBoundary.{u} := by
  intro _ X X₁ π₁ I E B _ hR hπ _ hE hB
  refine ⟨firstBlowupBoundary_aux π₁ I E B hR hπ hE hB, fun x hx => ?_⟩
  rw [Set.mem_preimage, hB]
  by_cases hxI : π₁.base x ∈ (I.support : Set X)
  · exact Or.inl (Or.inl hxI)
  · exact Or.inr fun hreg => hx ((isRegularLocalRing_stalk_iff_of_isBlowup_of_notMem hπ x hxI).mpr hreg)

theorem blowupIsIsoOverInvertibleLocus : BlowupIsIsoOverInvertibleLocus.{u} := by
  intro Y W _ ρ a ha V hV
  exact LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isIso_restrict_of_isInvertibleAt
    Y W ρ a ha V fun y hy => hV y hy

end Together.Embedded
