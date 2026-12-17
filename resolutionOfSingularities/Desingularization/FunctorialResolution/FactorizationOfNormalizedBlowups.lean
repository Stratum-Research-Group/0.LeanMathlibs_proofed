import Desingularization.FunctorialResolution.ProductOfCenters
import Desingularization.FunctorialResolution.NormalizationExistence.ExistenceAndUniqueness
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.Factorization

private theorem isIso_ι_restrict_self {Y : Scheme.{u}} (Z : Y.Opens) : IsIso (Z.ι ∣_ Z) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨y, hy⟩ : ∃ y : (Z.ι ⁻¹ᵁ Z : Z.toScheme.Opens).toScheme, (Z.ι ⁻¹ᵁ Z).ι y = x :=
    ⟨⟨x, by simp⟩, rfl⟩
  refine ⟨y, ?_⟩
  apply Z.ι.isOpenEmbedding.injective
  have h := congrArg (fun h : (Z.ι ⁻¹ᵁ Z : Z.toScheme.Opens).toScheme ⟶ Y => h y) (morphismRestrict_ι Z.ι Z)
  simp only [Scheme.Hom.comp_apply] at h
  rw [h, hy]

private theorem lift_through_integral_of_normal {B N Y : Scheme.{u}} [IsLocallyNoetherian B] [IsReduced B]
    [IsLocallyNoetherian Y] (ν : N ⟶ B) [IsIntegralHom ν] (a : Y ⟶ B) [QuasiCompact a] [QuasiSeparated a]
    (hY : IsNormalScheme Y) (S' : B.Opens) (hS' : Dense (S' : Set B))
    (hpre : Dense ((a ⁻¹ᵁ S' : Y.Opens) : Set Y)) [IsIso (a ∣_ S')] [IsIso (ν ∣_ S')] :
    ∃ ρ : Y ⟶ N, ρ ≫ ν = a := by
  let Z : Y.Opens := a ⁻¹ᵁ S'
  let g : (Z : Scheme.{u}) ⟶ B := Z.ι ≫ a
  have hg₁ : g = (a ∣_ S' ≫ inv (ν ∣_ S') ≫ (ν ⁻¹ᵁ S').ι) ≫ ν := by
    have h1 : inv (ν ∣_ S') ≫ (ν ⁻¹ᵁ S').ι ≫ ν = S'.ι := by
      rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    simp only [Category.assoc, h1, morphismRestrict_ι, g, Z]
  have hg₂ : g = (Z.ι ≫ a.toNormalization) ≫ a.fromNormalization := by
    simp [g]
  let D₁ := g.normalizationDesc _ ν hg₁
  let D₂ := g.normalizationDesc _ a.fromNormalization hg₂
  have hD₂ : D₂ ≫ a.fromNormalization = g.fromNormalization := g.normalizationDesc_comp _ _ hg₂
  have hZ : IsNormalScheme (Z : Scheme.{u}) :=
    NormalizationExistence.isNormalScheme_opens Z (fun x _ => hY x)
  have hgpre : g ⁻¹ᵁ S' = ⊤ := by
    ext x
    simp [g, Z]
  have hgd : Dense ((g ⁻¹ᵁ S' : Z.toScheme.Opens) : Set Z.toScheme) := by
    rw [hgpre]; simpa using dense_univ
  haveI : IsIso (g ∣_ S') := by
    rw [show g ∣_ S' = (Z.ι ∣_ (a ⁻¹ᵁ S')) ≫ a ∣_ S' from morphismRestrict_comp _ _ _]
    exact IsIso.comp_isIso' (isIso_ι_restrict_self Z) inferInstance
  haveI : IsIso D₂ := NormalizationExistence.isIso_of_integralClosure g.fromNormalization
    a.fromNormalization D₂ hD₂
    (fun V => NormalizationExistence.normalization_sections g hZ S' hS' hgd V _ rfl)
    (fun V => NormalizationExistence.normalization_sections a hY S' hS' hpre V _ rfl)
  refine ⟨a.toNormalization ≫ inv D₂ ≫ D₁, ?_⟩
  have hinv : inv D₂ ≫ g.fromNormalization = a.fromNormalization := by
    rw [IsIso.inv_comp_eq, hD₂]
  simp only [Category.assoc, D₁, Scheme.Hom.normalizationDesc_comp, hinv,
    Scheme.Hom.toNormalization_fromNormalization]

private theorem isIso_restrict_of_subset_compl_support {X B : Scheme.{u}} {b : B ⟶ X} {I : X.IdealSheafData}
    (hb : IsBlowupAlong b I) (W : X.Opens) (hW : (W : Set X) ⊆ (I.support : Set X)ᶜ) :
    IsIso (b ∣_ W) := by
  have hpb := Desingularization.Blowup.IsBlowupAlongIdealSheaf.pullback_snd_of_isOpenImmersion hb W.ι
  have htop : I.comap W.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact hW x.2
  rw [htop] at hpb
  haveI := Desingularization.Blowup.IsBlowupAlongIdealSheaf.isIso_of_top hpb
  show IsIso ((pullbackRestrictIsoRestrict b W).inv ≫ pullback.snd _ _)
  infer_instance

set_option maxHeartbeats 800000 in
theorem normalizedBlowup_factor : NormalizedBlowupFactorization.{u} := by
  intro X N Y _ _ μ π I₁ I₂ h1 h2 h3 h4
  have hμprop : IsProper μ := NormalizedBlowupComposition.isProper_of_isNormalizedBlowup h1
  have hπprop : IsProper π := NormalizedBlowupComposition.isProper_of_isNormalizedBlowup h2
  have h2' := h2
  obtain ⟨B₁, b₁, ν₁, hb₁, hμ, hν₁, hN, U₁, hU₁d, hU₁iso, hU₁pre⟩ := h1
  obtain ⟨B₂, b₂, ν₂, hb₂, hπ, hν₂, hY, -⟩ := h2'
  subst hμ
  haveI := hμprop
  haveI := hπprop
  haveI := hU₁iso
  haveI : IsProper b₁ := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb₁
  haveI : IsLocallyNoetherian B₁ := LocallyOfFiniteType.isLocallyNoetherian b₁
  obtain ⟨hB₁red, hB₁d⟩ := isReduced_of_isBlowup X B₁ b₁ I₁ hb₁ inferInstance
  haveI := hB₁red
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  haveI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (ν₁ ≫ b₁)
  obtain ⟨a, ha⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_lift hb₁ π h4
  subst ha
  haveI : QuasiCompact a := QuasiCompact.of_comp a b₁
  haveI : QuasiSeparated a := QuasiSeparated.of_comp a b₁
  
  obtain ⟨V₂, hV₂iso, hV₂d, hV₂pre, hV₂sub⟩ :=
    Composition.exists_dense_isIso_open_of_isNormalizedBlowup h2
      (Composition.dense_compl_support_of_isNowhereDense I₂ h3)
  haveI := hV₂iso
  let W₁ : X.Opens := ⟨(I₁.support : Set X)ᶜ, I₁.support.isClosed.isOpen_compl⟩
  haveI hW₁iso : IsIso (b₁ ∣_ W₁) := isIso_restrict_of_subset_compl_support hb₁ W₁ subset_rfl
  let V : X.Opens := V₂ ⊓ W₁
  have hπV : IsIso ((a ≫ b₁) ∣_ V) := Composition.isIso_restrict_of_le (a ≫ b₁) V₂ inf_le_left
  have hb₁V : IsIso (b₁ ∣_ V) := isIso_restrict_of_subset_compl_support hb₁ V (fun x hx => hx.2)
  haveI haV : IsIso (a ∣_ (b₁ ⁻¹ᵁ V)) := by
    have e := morphismRestrict_comp a b₁ V
    have : IsIso (a ∣_ (b₁ ⁻¹ᵁ V) ≫ b₁ ∣_ V) := e ▸ hπV
    exact IsIso.of_isIso_comp_right _ (b₁ ∣_ V)
  have hb₁Vd : Dense ((b₁ ⁻¹ᵁ V : B₁.Opens) : Set B₁) := by
    have h₁ : Dense (b₁ ⁻¹' (V₂ : Set X)) :=
      Composition.dense_preimage_of_isIso_restrict b₁ W₁ hB₁d hV₂d
    have h₂ := (Dense.inter_of_isOpen_left h₁ hB₁d (V₂.isOpen.preimage b₁.continuous))
    simpa [V, W₁, Set.preimage_inter] using h₂
  have hπVd : Dense (((a ≫ b₁) ⁻¹ᵁ V : Y.Opens) : Set Y) := by
    have hc : Dense (((I₁.comap (a ≫ b₁)).support : Set Y)ᶜ) :=
      Composition.dense_compl_support_of_isEffectiveCartier h4
    rw [Scheme.IdealSheafData.support_comap] at hc
    have h₂ := Dense.inter_of_isOpen_left hV₂pre hc ((a ≫ b₁) ⁻¹ᵁ V₂).isOpen
    simpa [V, W₁, Set.preimage_inter, Set.preimage_comp] using h₂
  let S' : B₁.Opens := U₁ ⊓ b₁ ⁻¹ᵁ V
  haveI haS' : IsIso (a ∣_ S') := Composition.isIso_restrict_of_le a (b₁ ⁻¹ᵁ V) inf_le_right
  haveI : IsIso (ν₁ ∣_ S') := Composition.isIso_restrict_of_le ν₁ U₁ inf_le_left
  have hS'd : Dense (S' : Set B₁) := Dense.inter_of_isOpen_left hU₁d hb₁Vd U₁.isOpen
  have hS'pre : Dense ((a ⁻¹ᵁ S' : Y.Opens) : Set Y) := by
    have h₁ : Dense (a ⁻¹' (U₁ : Set B₁)) :=
      Composition.dense_preimage_of_isIso_restrict a (b₁ ⁻¹ᵁ V) (by simpa using hπVd) hU₁d
    have h₂ := Dense.inter_of_isOpen_left h₁ (by simpa using hπVd) (U₁.isOpen.preimage a.continuous)
    simpa [S', Set.preimage_inter] using h₂
  obtain ⟨ρ, hρ⟩ := lift_through_integral_of_normal ν₁ a hY S' hS'd hS'pre
  subst hρ
  refine ⟨ρ, by rw [Category.assoc], ?_⟩

  obtain ⟨B', b', hb'⟩ :=
    Desingularization.Blowup.exists_isBlowupAlongIdealSheaf N (I₂.comap (ν₁ ≫ b₁))
  have hcartY : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
      (I₂.comap ((ρ ≫ ν₁) ≫ b₁)) :=
    Composition.isEffectiveCartier_comap_of_isNormalizedBlowup h2
  have hcart : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
      ((I₂.comap (ν₁ ≫ b₁)).comap ρ) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Category.assoc]; exact hcartY
  obtain ⟨ν', hν'⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_lift hb' ρ hcart
  subst hν'
  haveI : IsProper b' := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb'
  
  have hcB' : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
      (I₂.comap (b' ≫ ν₁ ≫ b₁)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact Desingularization.Blowup.IsBlowupAlongIdealSheaf.isLocallyGeneratedByNonZeroDivisor_comap hb'
  obtain ⟨c, hc⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_lift hb₂ _ hcB'
  have hνc : ν' ≫ c = ν₂ :=
    Desingularization.Blowup.IsBlowupAlongIdealSheaf.hom_ext hb₂ hcartY
      (by simp only [Category.assoc, hc]) hπ
  haveI : IsSeparated (c ≫ b₂) := by rw [hc]; infer_instance
  haveI : IsSeparated c := IsSeparated.of_comp c b₂
  haveI : IsFinite (ν' ≫ c) := by rw [hνc]; exact hν₂
  have hfin : IsFinite ν' := IsFinite.of_comp ν' c
  
  let T : N.Opens := ν₁ ⁻¹ᵁ S'
  have hρT : IsIso ((ν' ≫ b') ∣_ T) := by
    have e := morphismRestrict_comp (ν' ≫ b') ν₁ S'
    have : IsIso ((ν' ≫ b') ∣_ (ν₁ ⁻¹ᵁ S') ≫ ν₁ ∣_ S') := e ▸ haS'
    exact IsIso.of_isIso_comp_right _ (ν₁ ∣_ S')
  have hTd : Dense (T : Set N) := Composition.dense_preimage_of_isIso_restrict ν₁ U₁ hU₁pre hS'd
  have hTpre : Dense (((ν' ≫ b') ⁻¹ᵁ T : Y.Opens) : Set Y) := by
    simpa [T, Set.preimage_comp] using hS'pre
  have hTE : (T : Set N) ⊆ ((I₂.comap (ν₁ ≫ b₁)).support : Set N)ᶜ := by
    intro x hx hxE
    rw [Scheme.IdealSheafData.support_comap] at hxE
    have hx' : b₁ (ν₁ x) ∈ V₂ := hx.2.1
    exact hV₂sub hx' (by simpa using hxE)
  haveI hb'T : IsIso (b' ∣_ T) := isIso_restrict_of_subset_compl_support hb' T hTE
  have hiso : IsIso (ν' ∣_ (b' ⁻¹ᵁ T)) := by
    have e := morphismRestrict_comp ν' b' T
    have : IsIso (ν' ∣_ (b' ⁻¹ᵁ T) ≫ b' ∣_ T) := e ▸ hρT
    exact IsIso.of_isIso_comp_right _ (b' ∣_ T)
  haveI : IsReduced N := IntegralClosurePowers.isReduced_of_isNormalScheme hN
  obtain ⟨-, hB'd⟩ := isReduced_of_isBlowup N B' b' _ hb' inferInstance
  let W' : N.Opens := ⟨((I₂.comap (ν₁ ≫ b₁)).support : Set N)ᶜ,
    (I₂.comap (ν₁ ≫ b₁)).support.isClosed.isOpen_compl⟩
  haveI : IsIso (b' ∣_ W') := isIso_restrict_of_subset_compl_support hb' W' subset_rfl
  have hU'd : Dense ((b' ⁻¹ᵁ T : B'.Opens) : Set B') :=
    Composition.dense_preimage_of_isIso_restrict b' W' hB'd hTd
  refine (NormalizedTower.isNormalizedBlowup_iff _ _).2 ⟨B', b', ν', hb', rfl, ?_⟩
  unfold Ingredients.IsNormalization
  exact ⟨hfin, hY, b' ⁻¹ᵁ T, hU'd, hiso, by simpa [Set.preimage_comp] using hTpre⟩

end Desingularization.FunctorialResolution
