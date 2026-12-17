import Desingularization.FunctorialResolution.BaseChangeTheorem
import Desingularization.FunctorialResolution.Composition.DensityUnderComposition
import Desingularization.FunctorialResolution.Composition.EffectiveCartierUnderComposition
import Desingularization.FunctorialResolution.EffectiveCartierFromStalks
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.Ingredients.RelativeNormalization
import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.FunctorialResolution.LocalBlowupTower.EffectiveCartierSupport
import Desingularization.FunctorialResolution.LocalBlowupTower.SpecStalkPullback
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.LocallyCanonicalTower
import Desingularization.FunctorialResolution.NormalizationConductor.PulledBackPowers
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.OfNormalization.NormalizedBlowupOfNormalization
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SupportOfSingularIdeal
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.NormalizedBlowupIdealRelations
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.ProductOfCenters
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SecondStage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.second_stage (hSC : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u}) (hISj : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularIdealCanonical.{u}) (hEI : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExtendedIdealInvariant.{u})
    [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X) (hw : R.IsGenericUnresolvedPoint W w)
    (𝔞 𝔟 : Ideal Γ(W.variety.X, ⊤))
    (h𝔞 : ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine Y.variety.X → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W,
      𝔞.map b₁.morphism.appTop.hom = 𝔞.map b₂.morphism.appTop.hom ∧ 𝔟.map b₁.morphism.appTop.hom = 𝔟.map b₂.morphism.appTop.hom)
    (m : ℕ) (Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (Nj Z : Scheme.{u}) (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) (K2 KK₀ : Nj.IdealSheafData) (n' : ℕ)
    (c0 : Γ(W.variety.X, ⊤)) (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z))
    (hA : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsFirstStage R W hW w 𝔞 m Cn Nj Z ν σ K2 KK₀ n' c0 e) :
    ∃ J : (R.localStage W w).IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ) J ∧
      (J.support : Set (R.localStage W w)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber R W w ∧ _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w J := by
  haveI : IsAffine W.variety.X := hW
  obtain ⟨hνN, hμ, hσ, hK2, hKK₀, hc0, hc0a, hc0S, hreg, hinv, -, -, -⟩ := hA
  have hcl : IsClosed (R.unresolvedLocus W) := hSC k p s j R W
  haveI : IsNoetherian W.variety.X := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  haveI : IsProper ((R.tower W).p j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R W j
  haveI : IsLocallyNoetherian ((R.tower W).Y j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isLocallyNoetherian_stage R W j
  obtain ⟨hSN, hSR⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R W w
  haveI := hSN
  haveI := hSR
  haveI : IsFinite ν := hνN.1
  haveI : IsLocallyNoetherian Nj := LocallyOfFiniteType.isLocallyNoetherian ν
  have hsq : IsPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) (R.localStageToSpecStalk W w) ((R.tower W).p j) (W.variety.X.fromSpecStalk w) :=
    IsPullback.of_hasPullback _ _
  have hsqN : IsPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) := IsPullback.of_hasPullback _ _
  have hbigN := hsqN.paste_vert hsq
  obtain ⟨-, hBCnrm, hBCnd⟩ := _root_.Desingularization.FunctorialResolution.local_base_change W.variety.X ((R.tower W).Y j) (R.localStage W w) w ((R.tower W).p j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) _ hsq
  have hνw : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalization (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) := hBCnrm Nj ν hνN
  haveI : IsFinite (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) := hνw.1
  haveI : IsLocallyNoetherian (pullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w)) := LocallyOfFiniteType.isLocallyNoetherian (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν)
  obtain ⟨hBCnblN, -, hBCndN⟩ := _root_.Desingularization.FunctorialResolution.local_base_change W.variety.X Nj (pullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w)) w (ν ≫ (R.tower W).p j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) _ hbigN
  have hσw : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) (K2.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) := hBCnblN Z σ K2 hσ
  haveI : IsProper (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) := _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.isProper_of_isNormalizedBlowup hσw
  haveI : IsLocallyNoetherian (pullback σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν))
  have hsqZ : IsPullback (pullback.fst σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) :=
    IsPullback.of_hasPullback _ _
  have hbigZ := hsqZ.paste_vert hbigN
  have hpt : ∀ y, (ν ≫ (R.tower W).p j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν y) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν y) := by
    intro y
    rw [← Scheme.Hom.comp_apply, hbigN.w, Scheme.Hom.comp_apply]
    rfl
  set Zc : Set W.variety.X := ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {c0})).support : Set W.variety.X) with hZc
  have hZcc : IsClosed Zc := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {c0})).support.isClosed
  have hZcn : IsNowhereDense Zc := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isNowhereDense_support_of_isEffectiveCartier (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.isEffectiveCartier_span_nonZeroDivisor W.variety.X c0 hc0)
  have h𝔞Z : 0 < n' → ∀ y, y ∈ (Scheme.IdealSheafData.ofIdealTop 𝔞).support → y ∈ Zc := fun hn y hy =>
    _root_.Desingularization.FunctorialResolution.LocalBlowupTower.support_ofIdeal_top_antitone ((Ideal.span_singleton_le_iff_mem _).2 (hc0a hn)) hy
  have hSZ : ∀ y, y ∈ (Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).support → y ∈ Zc := fun y hy =>
    _root_.Desingularization.FunctorialResolution.LocalBlowupTower.support_ofIdeal_top_antitone ((Ideal.span_singleton_le_iff_mem _).2 hc0S) hy
  obtain ⟨Rg, -, -, hRg⟩ := R.tower_admissible W
  obtain ⟨-, -, -, -, -, hRd, hRi, -⟩ := hRg j
  have hZY : IsNowhereDense (((R.tower W).p j) ⁻¹' Zc) := _root_.Desingularization.FunctorialResolution.NormalizedTower.isNowhereDense_preimage_of_isIso_restrict _ Rg hRd hZcc hZcn
  have hZYc : IsClosed (((R.tower W).p j) ⁻¹' Zc) := hZcc.preimage ((R.tower W).p j).continuous
  obtain ⟨-, -, U, -, hUi, hUp⟩ := hνN
  have hZN : IsNowhereDense (ν ⁻¹' (((R.tower W).p j) ⁻¹' Zc)) := _root_.Desingularization.FunctorialResolution.NormalizedTower.isNowhereDense_preimage_of_isIso_restrict ν U hUp hZYc hZY
  have hZNw : IsNowhereDense (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν ⁻¹' (ν ⁻¹' (((R.tower W).p j) ⁻¹' Zc))) :=
    hBCndN _ (hZYc.preimage ν.continuous) hZN
  obtain ⟨sx, hs⟩ := _root_.Desingularization.FunctorialResolution.conductor_of_normalization (R.localStage W w) (pullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)) hνw
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.mem_support_of_not_normal R W hcl w)
  set K := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localizedPushforwardIdeal R W w ν K2 sx with hKdef
  have hKc : K.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) =
      ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν)) ^ sx * K2.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) :=
    hs sx le_rfl (K2.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν))
  have hsuppK : ∀ y, y ∈ (K.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν)).support → (ν ≫ (R.tower W).p j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν y) ∈ Zc := by
    intro y hy
    rw [hKc] at hy
    rcases _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_mul hy with hy | hy
    · have := _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_of_mem_support_pow hy))
      rw [hpt]; exact hSZ _ this
    · have hy := _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 hy
      rw [hK2] at hy
      rcases _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_mul hy with hy | hy
      · rcases Nat.eq_zero_or_pos n' with h0 | hpos
        · rw [h0, pow_zero, Scheme.IdealSheafData.one_eq_top] at hy
          simp at hy
        · exact h𝔞Z hpos _ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_of_mem_support_pow hy))
      · exact hSZ _ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 (hKK₀ hy))
  have hKnd : IsNowhereDense (K.support : Set (R.localStage W w)) := by
    refine (hBCnd _ hZYc hZY).mono ?_
    intro x hx
    obtain ⟨y, rfl⟩ := _root_.Desingularization.FunctorialResolution.NormalizedTower.surjective_of_isNormalization hνw x
    have := hsuppK y (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.2 hx)
    rw [hpt] at this
    show (R.tower W).p j (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν y)) ∈ Zc
    have hc : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w ≫ (R.tower W).p j = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w := pullback.condition
    rw [← Scheme.Hom.comp_apply, hc]
    exact this
  have hKcnd : IsNowhereDense ((K.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν)).support : Set _) :=
    hZNw.mono fun y hy => hsuppK y hy
  let π := pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν
  have hπe : pullback.fst σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ (σ ≫ ν ≫ (R.tower W).p j) = π ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w := by
    rw [hbigZ.w]; simp [π]
  have hgen : ∀ zw, (σ ≫ ν ≫ (R.tower W).p j) (pullback.fst σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) zw) ⤳ w := fun zw =>
    _root_.Desingularization.FunctorialResolution.LocalBlowupTower.specializes_of_isPullback_specStalk w _ _ _ hbigZ zw
  have hstZ : ∀ zw, IsIso ((pullback.fst σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)).stalkMap zw) := fun zw =>
    _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isIso_stalkMap_of_isPullback_specStalk w _ _ _ hbigZ zw
  have hECI : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap π) := by
    rw [← Scheme.IdealSheafData.comap_comp]
    refine _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isEffectiveCartier_comap_of_stalkwise_principal _root_.Desingularization.FunctorialResolution.isEffectiveCartier_of_stalks (π ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) fun zw => ?_
    have := hstZ zw
    rw [← hπe]
    exact _root_.Desingularization.FunctorialResolution.LocalBlowupTower.stalkwise_principal_of_isIso_stalkMap _ _ _ zw (hreg _ (hgen zw)).2
  have hregZ : ∀ zw, IsRegularLocalRing ((pullback σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)).presheaf.stalk zw) := by
    intro zw
    have := hstZ zw
    have := (hreg _ (hgen zw)).1
    exact IsRegularLocalRing.of_ringEquiv (asIso ((pullback.fst σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)).stalkMap zw)).commRingCatIsoToRingEquiv
  have hσK : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) (K.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν)) := by
    rw [hKc]
    refine _root_.Desingularization.FunctorialResolution.normalizedBlowup_mul _ _ _ _ _ hσw ?_
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.FunctorialResolution.Composition.isEffectiveCartier_pow hECI sx
  obtain ⟨Bk, bk, hbk⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf (R.localStage W w) K
  obtain ⟨ν', hν'b, hν'⟩ := _root_.Desingularization.FunctorialResolution.normalizedBlowup_of_normalization (R.localStage W w) Bk (pullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w)) (pullback σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν))
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) K bk (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) hνw hKnd hbk hσK
  have hπ : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π K := by
    have := _root_.Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_of_isNormalization hbk hν'
    rwa [hν'b] at this
  have hZn : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalScheme (pullback σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := hσw
    exact h
  haveI : IsReduced (pullback σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) := _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.isReduced_of_isNormalScheme hZn
  obtain ⟨V, hVi, hVd, hVp, -⟩ := _root_.Desingularization.FunctorialResolution.Composition.exists_dense_isIso_open_of_isNormalizedBlowup hσK (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.dense_compl_support_of_isNowhereDense _ hKcnd)
  have hrn := _root_.Desingularization.FunctorialResolution.Ingredients.relative_normalization _ _ _ (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) hνw.2.1 ⟨V, hVd, hVi, hVp⟩
  set e := asIso (π.normalizationDesc (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) rfl) with he
  have heν : e.hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν = π.fromNormalization := Scheme.Hom.normalizationDesc_comp π (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) rfl
  have hmor : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν ≫ ν ≫ (R.tower W).p j = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w := by
    rw [hbigN.w, Category.assoc]
  set Lb := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w 𝔞) ^ n' with hLb
  set KK := (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν)) ^ sx * KK₀.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)).comap e.hom with hKK
  have hLbc : Lb.comap π.fromNormalization =
      (((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.tower W).p j)).comap (e.hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) ^ n' := by
    have : (e.hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w = (e.hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ ν ≫ (R.tower W).p j := by
      rw [Category.assoc, Category.assoc, hmor]
    rw [hLb, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← heν, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, this]
  have hKL : K.comap π.fromNormalization = Lb.comap π.fromNormalization * KK := by
    rw [hLbc, ← heν, Scheme.IdealSheafData.comap_comp, hKc, hK2, hKK]
    simp only [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    rw [← Scheme.IdealSheafData.comap_comp (f := e.hom) (g := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)]
    ring
  have hECL : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (Lb.comap π.fromNormalization) := by
    rw [hLbc]
    refine _root_.Desingularization.FunctorialResolution.Composition.isEffectiveCartier_pow (_root_.Desingularization.FunctorialResolution.Composition.isEffectiveCartier_comap_of_dense_injective _ (_root_.Desingularization.FunctorialResolution.Composition.isEffectiveCartier_comap_of_isNormalizedBlowup hμ) ?_ ?_) n'
    · intro t
      have : IsDomain ((pullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w)).presheaf.stalk (e.hom t)) := (hνw.2.1 _).1
      exact _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isDomain_of_iso (e.hom.stalkMap t)
    · have hall : ∀ t, Function.Injective ((e.hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν).stalkMap t).hom := by
        intro t
        have := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isIso_stalkMap_of_isPullback_specStalk w _ _ _ hbigN (e.hom t)
        rw [Scheme.Hom.stalkMap_comp]
        exact (asIso ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν).stalkMap (e.hom t) ≫ e.hom.stalkMap t)).commRingCatIsoToRingEquiv.injective
      simp only [hall, Set.ofPred_true]
      exact dense_univ
  have hKKs : (KK.support : Set π.normalization) ⊆ (π.fromNormalization ≫ R.localStageToSpecStalk W w) ⁻¹'
      {IsLocalRing.closedPoint (W.variety.X.presheaf.stalk w)} := by
    intro t ht
    rw [hKK] at ht
    replace ht := _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 ht
    have h1 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν (e.hom t)) ∈ (Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).support := by
      rcases _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_mul ht with h | h
      · exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_of_mem_support_pow h))
      · rw [← hpt]; exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 (hKK₀ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 h))
    have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.eq_closedPoint_of_mem_support R W hcl w hw _ h1
    show (π.fromNormalization ≫ R.localStageToSpecStalk W w) t = _
    rw [← heν, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact this
  have hinvL : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w Lb := by
    intro Y y hy a b ha hb
    rw [hLb, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      hEI k s j R W hW w 𝔞 (fun Y hY b₁ b₂ => (h𝔞 Y hY b₁ b₂).1) Y y hy a b ha hb]
  have hinvI : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)) :=
    hEI k s j R W hW w _ fun Y hY b₁ b₂ => by
      rw [hISj k p s j R W Y hW hY b₁, hISj k p s j R W Y hW hY b₂]
  obtain ⟨J, hJb, hJs, hJi⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.normalized_blowup_ideal_relation k p s j R W w hw K Lb (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W))
    (pullback σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) π KK hπ hKnd hregZ hECI hECL hKL hKKs (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.mem_support_of_not_normal R W hcl w)
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.support_extended_singularIdeal_eq_closedFiber R W hcl w hw) (hinv sx) hinvL hinvI
  exact ⟨J, hJb, hJs.trans (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.support_extended_singularIdeal_eq_closedFiber R W hcl w hw), hJi⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SecondStage
