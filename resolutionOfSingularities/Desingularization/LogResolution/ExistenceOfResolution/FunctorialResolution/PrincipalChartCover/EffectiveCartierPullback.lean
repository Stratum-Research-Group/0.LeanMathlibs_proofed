import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupPrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.EffectiveCartierPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.isEffectiveCartier_comap_comp {X W₁ W₂ : Scheme.{u}} {π₁ : W₁ ⟶ X} {π₂ : W₂ ⟶ W₁} {I : X.IdealSheafData}
    {J : W₁.IdealSheafData} (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ I) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ J) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (π₂ ≫ π₁)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap π₁) := h₁.1
  have hJ2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap π₂) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup h₂
  obtain ⟨B₂, b₂, ν₂, hb₂, hνb, -, hN, U₂, -, hiso, hpre⟩ := h₂
  subst hνb
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_dense (ν₂ ≫ b₂) hL (fun t => (hN t).1) ?_
  have hD : Dense (((ν₂ ⁻¹ᵁ U₂ : W₂.Opens) : Set W₂) ∩ ((J.comap (ν₂ ≫ b₂)).support : Set W₂)ᶜ) :=
    hpre.inter_of_isOpen_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hJ2) (ν₂ ⁻¹ᵁ U₂).2
  refine hD.mono ?_
  rintro t ⟨ht1, ht2⟩
  have ht2' : ν₂ t ∈ b₂ ⁻¹ᵁ J.support.compl := by
    rw [Scheme.IdealSheafData.support_comap] at ht2
    exact ht2
  have i1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict ν₂ U₂ t ht1
  have : IsIso (b₂ ∣_ J.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b₂ J hb₂
  have i2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict b₂ J.support.compl (ν₂ t) ht2'
  intro a c hac
  simp only [Scheme.Hom.stalkMap_comp] at hac
  exact i2 (i1 hac)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.exists_isEffectiveCartier_composedIdeal_comap {X W₁ W₂ : Scheme.{u}} [IsNoetherian X] (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData)
    (J : W₁.IdealSheafData) (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ I) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ J) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).comap (π₂ ≫ π₁)) := by
  obtain ⟨d₀, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.eventually_comap_kernelOfPowMul_eq_pow_mul π₁ I J h₁
  refine ⟨d₀, fun d hd' => ?_⟩
  have hIW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.isEffectiveCartier_comap_comp h₁ h₂
  rw [Scheme.IdealSheafData.comap_comp] at hIW
  rw [Scheme.IdealSheafData.comap_comp, hd d hd', _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_pow hIW d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup h₂)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.exists_dense_isIso_restrict {X W₁ W₂ : Scheme.{u}} [IsNoetherian X] (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData)
    (J : W₁.IdealSheafData) (hI : IsNowhereDense (I.support : Set X)) (hJ : IsNowhereDense (J.support : Set W₁))
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ I) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ J) (d : ℕ) (B' : Scheme.{u}) (b' : B' ⟶ X)
    (ν' : W₂ ⟶ B') (hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d)) (hν : ν' ≫ b' = π₂ ≫ π₁) :
    ∃ U : B'.Opens, Dense (U : Set B') ∧ IsIso (ν' ∣_ U) ∧ Dense ((ν' ⁻¹ᵁ U : W₂.Opens) : Set W₂) := by
  have : IsProper π₁ := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf h₁
  let V₁ : X.Opens := I.support.compl
  have hV1iso : IsIso (π₁ ∣_ V₁) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ π₁ I h₁
  have hV1d : Dense (V₁ : Set X) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isNowhereDense I hI
  have hV1pre : Dense ((π₁ ⁻¹ᵁ V₁ : W₁.Opens) : Set W₁) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor h₁.1
    rw [Scheme.IdealSheafData.support_comap] at this
    exact this
  obtain ⟨V₂, hV2iso, hV2d, hV2pre, hV2sub⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup h₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isNowhereDense J hJ)
  let O : W₁.Opens := π₁ ⁻¹ᵁ V₁ ⊓ V₂
  have hOd : Dense (O : Set W₁) := hV1pre.inter_of_isOpen_left hV2d (π₁ ⁻¹ᵁ V₁).2
  have hOsub : (O : Set W₁) ⊆ (π₁ ⁻¹ᵁ V₁ : Set W₁) := Set.inter_subset_left
  let V : X.Opens := ⟨π₁ '' O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isOpen_image_of_isIso_restrict π₁ V₁ O.2 hOsub⟩
  have hpreV : π₁ ⁻¹' (V : Set X) = O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.preimage_image_of_isIso_restrict π₁ V₁ hOsub
  have hVV1 : V ≤ V₁ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hOsub hx
  have hπ1V : IsIso (π₁ ∣_ V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le π₁ V₁ hVV1
  have hπ2V : IsIso (π₂ ∣_ (π₁ ⁻¹ᵁ V)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le π₂ V₂ (fun x hx => by
    have : x ∈ (O : Set W₁) := hpreV ▸ hx
    exact this.2)
  have hπV : IsIso ((π₂ ≫ π₁) ∣_ V) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hπ2V hπ1V
  have hVd : Dense (V : Set X) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_image_of_isIso_restrict π₁ V₁ hV1d hOd
  have hπpre : Dense (((π₂ ≫ π₁) ⁻¹ᵁ V : W₂.Opens) : Set W₂) := by
    show Dense (π₂ ⁻¹' (π₁ ⁻¹' (V : Set X)))
    rw [hpreV]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_preimage_of_isIso_restrict π₂ V₂ hV2pre hOd
  have hVK : V ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).support.compl := by
    intro x hx hxK
    have hK : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).support : Set X) =
        closure (π₁ '' ((((I.comap π₁) ^ d * J).support : Set W₁))) := by
      show ((((I.comap π₁) ^ d * J).map π₁).support : Set X) = _
      rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
    have hxK' : x ∈ closure (π₁ '' ((((I.comap π₁) ^ d * J).support : Set W₁))) := hK ▸ hxK
    obtain ⟨y, hyV, w, hw, rfl⟩ := mem_closure_iff.1 hxK' (V : Set X) V.2 hx
    have hwO : w ∈ (O : Set W₁) := hpreV ▸ hyV
    rw [Scheme.IdealSheafData.support_mul] at hw
    rcases hw with hw | hw
    · rcases d with _ | d
      · simp at hw
      · rw [Scheme.IdealSheafData.support_pow_succ, Scheme.IdealSheafData.support_comap] at hw
        exact hwO.1 hw
    · exact hV2sub hwO.2 hw
  have hb'iso : IsIso (b' ∣_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b' _ hb'
  have hb'V : IsIso (b' ∣_ V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le b' _ hVK
  refine ⟨b' ⁻¹ᵁ V, ?_, ?_, ?_⟩
  · have hE : Dense ((b' ⁻¹ᵁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).support.compl : B'.Opens) : Set B') := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hb'.1
      rw [Scheme.IdealSheafData.support_comap] at this
      exact this
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_preimage_of_isIso_restrict b' _ hE hVd
  · have key : ∀ g : W₂ ⟶ X, g = π₂ ≫ π₁ → IsIso (g ∣_ V) := by
      rintro g rfl
      exact hπV
    have h := key _ hν
    rw [morphismRestrict_comp] at h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (ν' ∣_ b' ⁻¹ᵁ V) (b' ∣_ V) hb'V h
  · have e : ((ν' ⁻¹ᵁ (b' ⁻¹ᵁ V) : W₂.Opens) : Set W₂) = (((π₂ ≫ π₁) ⁻¹ᵁ V : W₂.Opens) : Set W₂) := by
      rw [← hν]
      rfl
    rw [e]
    exact hπpre

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.EffectiveCartierPullback
