import Desingularization.FunctorialResolution.Factorization.OpenImagesAndPreimages
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.Factorization

private theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens}
    (hVU : V ≤ U) [IsIso (f ∣_ U)] : IsIso (f ∣_ V) := by
  have h1 : IsIso ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)) := inferInstance
  have h2 := (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V))
  have h3 : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hVU
  rw [h3] at h2
  exact h2.mp h1

theorem normalizedBlowup_mul : NormalizedBlowupMulEffectiveCartier.{u} := by
  intro X Y _ f I J hf hI
  obtain ⟨B, b, ν, hb, hνb, hν⟩ := (NormalizedTower.isNormalizedBlowup_iff f J).mp hf
  have hb2 : Blowup.IsBlowupAlongIdealSheaf b J := hb
  have hJf : IsLocallyGeneratedByNonZeroDivisor (J.comap f) :=
    Composition.isEffectiveCartier_comap_of_isNormalizedBlowup hf
  have hIJf : IsLocallyGeneratedByNonZeroDivisor ((I * J).comap f) := by
    rw [Scheme.IdealSheafData.comap_mul]
    exact Composition.isEffectiveCartier_mul hI hJf
  obtain ⟨B', b', hb'⟩ := Blowup.exists_isBlowupAlongIdealSheaf X (I * J)
  have hIJb' : IsLocallyGeneratedByNonZeroDivisor ((I * J).comap b') :=
    hb'.isLocallyGeneratedByNonZeroDivisor_comap
  have hJb' : IsLocallyGeneratedByNonZeroDivisor (J.comap b') := by
    have h := hIJb'
    rw [Scheme.IdealSheafData.comap_mul] at h
    exact BlowupLifting.isEffectiveCartier_right_of_mul h
  obtain ⟨d, hd⟩ := hb2.exists_lift b' hJb'
  obtain ⟨ν', hν'⟩ := hb'.exists_lift f hIJf
  have hνd : ν' ≫ d = ν :=
    hb2.hom_ext hJf (by rw [Category.assoc, hd, hν']) hνb
  refine (NormalizedTower.isNormalizedBlowup_iff f (I * J)).mpr ⟨B', b', ν', hb', hν', ?_⟩
  obtain ⟨hνfin, hY, U, hU, hνU, hνU'⟩ := hν
  refine ⟨?_, hY, ?_⟩
  · haveI : IsProper b' := Blowup.isProper_of_isBlowupAlongIdealSheaf hb'
    haveI : IsSeparated (d ≫ b) := by rw [hd]; infer_instance
    haveI : IsSeparated d := IsSeparated.of_comp d b
    haveI : IsFinite (ν' ≫ d) := by rw [hνd]; exact hνfin
    exact IsFinite.of_comp ν' d
  · set V : X.Opens := (I * J).support.compl with hV
    haveI hb'V : IsIso (b' ∣_ V) := Blowup.blowupIsIsoOffCenter _ _ b' (I * J) hb'
    haveI : IsIso (b ∣_ J.support.compl) := Blowup.blowupIsIsoOffCenter _ _ b J hb2
    have hVJ : V ≤ J.support.compl := by
      intro x hx hxJ
      have hle : I * J ≤ J := mul_le_of_le_one_of_le (fun _ _ _ => trivial) fun _ _ h => h
      exact hx (Scheme.IdealSheafData.support_antitone hle hxJ)
    haveI hbV : IsIso (b ∣_ V) := isIso_morphismRestrict_of_le b hVJ
    haveI hdV : IsIso (d ∣_ (b ⁻¹ᵁ V)) := by
      have h : IsIso ((d ≫ b) ∣_ V) := by rw [hd]; exact hb'V
      rw [morphismRestrict_comp] at h
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (d ∣_ (b ⁻¹ᵁ V)) (b ∣_ V) _ h
    set W₀ : B.Opens := U ⊓ b ⁻¹ᵁ V with hW₀
    haveI : IsIso (ν ∣_ U) := hνU
    have hpt : ∀ y, ν y = d (ν' y) := fun y => by rw [← hνd]; rfl
    have hpt' : ∀ t, b' t = b (d t) := fun t => by rw [← hd]; rfl
    have hpt'' : ∀ y, f y = b (ν y) := fun y => by rw [← hνb]; rfl
    refine ⟨d ⁻¹ᵁ W₀, ?_, ?_, ?_⟩
    · have hT₀ : Dense ((b' ⁻¹ᵁ V : B'.Opens) : Set B') := by
        refine (Composition.dense_compl_support_of_isEffectiveCartier hIJb').mono ?_
        intro t ht
        show b' t ∉ (I * J).support
        intro h
        exact ht (Scheme.IdealSheafData.mem_support_comap.mpr h)
      have := Factorization.dense_preimage_of_open_image d (T₀ := ((b' ⁻¹ᵁ V : B'.Opens) : Set B'))
        (O := ((b ⁻¹ᵁ V : B.Opens) : Set B)) (G := ((W₀ : B.Opens) : Set B)) hT₀ (b' ⁻¹ᵁ V).isOpen
        (fun O' hO' hO'T => Factorization.isOpen_image_of_subset d (b ⁻¹ᵁ V) hO' (by
          intro t ht
          have := hO'T ht
          show b (d t) ∈ V
          rw [← hpt']
          exact this))
        (fun t ht => by
          show b (d t) ∈ V
          rw [← hpt']
          exact ht)
        (fun O' hO' hne hO'O => by
          obtain ⟨x, hxO, hxU⟩ := hU.inter_open_nonempty O' hO' hne
          exact ⟨x, hxO, hxU, hO'O hxO⟩)
      exact this
    · haveI h1 : IsIso (ν ∣_ W₀) := isIso_morphismRestrict_of_le ν inf_le_left
      haveI h2 : IsIso (d ∣_ W₀) := isIso_morphismRestrict_of_le d inf_le_right
      have h : IsIso ((ν' ≫ d) ∣_ W₀) := by rw [hνd]; exact h1
      rw [morphismRestrict_comp] at h
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (ν' ∣_ (d ⁻¹ᵁ W₀)) (d ∣_ W₀) _ h
    · have hfV : Dense ((f ⁻¹ᵁ V : Y.Opens) : Set Y) := by
        refine (Composition.dense_compl_support_of_isEffectiveCartier hIJf).mono ?_
        intro y hy
        show f y ∉ (I * J).support
        intro h
        exact hy (Scheme.IdealSheafData.mem_support_comap.mpr h)
      refine (Dense.inter_of_isOpen_left hνU' hfV (ν ⁻¹ᵁ U).isOpen).mono ?_
      rintro y ⟨hy1, hy2⟩
      have hy1' : ν y ∈ U := hy1
      have hy2' : f y ∈ V := hy2
      show d (ν' y) ∈ U ∧ b (d (ν' y)) ∈ V
      rw [← hpt]
      exact ⟨hy1', by rw [← hpt'']; exact hy2'⟩

end Desingularization.FunctorialResolution
