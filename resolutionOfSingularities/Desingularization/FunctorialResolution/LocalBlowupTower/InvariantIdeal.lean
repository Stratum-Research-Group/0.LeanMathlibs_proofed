import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.InvariantIdealOfNormalizedBlowup
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.LocalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.NormalizedBlowupComposition

variable {k : Type u} [Field k] {j : ℕ}

theorem exists_invariant_ideal_of_first_stage (hBC : NormalizedBlowupLocalBaseChange.{u}) (hRN : NormalizationDescIsIsoOfBirational.{u}) (hCond : NormalizationPushPullPowMul.{u}) (hMul : NormalizedBlowupMulEffectiveCartier.{u})
    (hEI : ExtendedIdealInvariant.{u}) (hEC : IsEffectiveCartierOfStalkwisePrincipal.{u}) [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) (hw : R.IsGenericSingularPoint W w) (𝔞 : Ideal Γ(W.scheme, ⊤))
    (h𝔞 : ∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, 𝔞.map b₁.f.appTop.hom = 𝔞.map b₂.f.appTop.hom)
    (Nj Z : Scheme.{u}) (ν : Nj ⟶ (R.T W).stage j) (σ : Z ⟶ Nj) (K2 KK₀ : Nj.IdealSheafData) (n' : ℕ)
    (c0 : Γ(W.scheme, ⊤)) (hA : FirstStage R W w 𝔞 Nj Z ν σ K2 KK₀ n' c0) :
    ∃ J : (R.localScheme W w).IdealSheafData, R.IsResolvingLocalCenter W w J ∧ R.IsInvariantLocalCenter W w J := by
  classical
  have : IsAffine W.scheme := hW
  obtain ⟨hν, hνp, hσ, hK2, hKK₀, hc0, hc0a, hc0s, hreg, hinv⟩ := hA
  have hLNT : IsLocallyNoetherian ((R.T W).stage j) := NormalizedTower.stage_isLocallyNoetherian R W j
  have : IsFinite ν := hν.1
  have hLNN : IsLocallyNoetherian Nj := LocallyOfFiniteType.isLocallyNoetherian ν
  have : LocallyOfFiniteType ((R.T W).toBase j) := by
    have := NormalizedTower.stage_locallyOfFiniteType R W j
    exact locallyOfFiniteType_of_comp _ W.structureMap
  have : IsLocallyNoetherian W.scheme := by
    have := W.locally_of_finite_type
    exact LocallyOfFiniteType.isLocallyNoetherian W.structureMap
  have hLNL : IsLocallyNoetherian (R.localScheme W w) := by
    dsimp only [FunctorialBlowupTower.localScheme]; infer_instance
  have hLNP : IsLocallyNoetherian (pullback ν (locToTower R W w)) := inferInstance
  have hLsq : IsPullback (locToTower R W w) (R.localSchemeToSpecStalk W w) ((R.T W).toBase j)
      (W.scheme.fromSpecStalk w) := IsPullback.of_hasPullback _ _
  have hPsq : IsPullback (pullback.fst ν (locToTower R W w))
      (pullback.snd ν (locToTower R W w) ≫ R.localSchemeToSpecStalk W w) (ν ≫ (R.T W).toBase j)
      (W.scheme.fromSpecStalk w) := (IsPullback.of_hasPullback _ _).paste_vert hLsq
  obtain ⟨-, hgN, hnd⟩ := hBC W.scheme _ _ w _ _ _ hLsq
  obtain ⟨hσ'N, -, -⟩ := hBC W.scheme Nj _ w _ _ _ hPsq
  have hg : IsNormalization (pullback.snd ν (locToTower R W w)) := hgN _ ν hν
  have hσ' : IsNormalizedBlowup (pullback.snd σ (pullback.fst ν (locToTower R W w)))
      (K2.comap (pullback.fst ν (locToTower R W w))) := hσ'N _ σ K2 hσ
  have hXsq : IsPullback (pullback.fst σ (pullback.fst ν (locToTower R W w)))
      (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫
        pullback.snd ν (locToTower R W w) ≫ R.localSchemeToSpecStalk W w)
      (σ ≫ ν ≫ (R.T W).toBase j) (W.scheme.fromSpecStalk w) :=
    (IsPullback.of_hasPullback _ _).paste_vert hPsq
  have : IsProper σ := isProper_of_isNormalizedBlowup hσ
  have hLNX : IsLocallyNoetherian (pullback σ (pullback.fst ν (locToTower R W w))) := inferInstance
  have : IsProper ((R.T W).toBase j) := NormalizedTower.stage_isProper R W j
  have : QuasiCompact (R.localSchemeToSpecStalk W w) := by
    show QuasiCompact (pullback.snd ((R.T W).toBase j) (W.scheme.fromSpecStalk w)); infer_instance
  have : CompactSpace (R.localScheme W w) :=
    QuasiCompact.compactSpace_of_compactSpace (R.localSchemeToSpecStalk W w)
  have : IsNoetherian (R.localScheme W w) := AlgebraicGeometry.IsNoetherian.mk
  have : IsReduced ((R.T W).stage j) := NormalizedTower.stage_isReduced R W j
  have : ∀ x : R.localScheme W w, _root_.IsReduced ((R.localScheme W w).presheaf.stalk x) := by
    intro x
    have := isIso_stalkMap_of_isPullback_specStalk w _ _ _ hLsq x
    exact isReduced_of_injective
      (asIso ((locToTower R W w).stalkMap x)).symm.commRingCatIsoToRingEquiv.toRingHom
      (asIso ((locToTower R W w).stalkMap x)).symm.commRingCatIsoToRingEquiv.injective
  have : IsReduced (R.localScheme W w) := isReduced_of_isReduced_stalk _
  obtain ⟨s₀, hs₀⟩ := hCond (R.localScheme W w) _ (pullback.snd ν (locToTower R W w))
    (extendToLocalization R W w (singularLocusIdeal R W)) hg
    (fun x hx => mem_support_of_not_normal R W w x hx)
  have hKg : (localizedPushforwardIdeal R W w ν K2 s₀).comap (pullback.snd ν (locToTower R W w)) =
      ((extendToLocalization R W w (singularLocusIdeal R W)).comap (pullback.snd ν (locToTower R W w))) ^ s₀ *
        K2.comap (pullback.fst ν (locToTower R W w)) := hs₀ s₀ le_rfl _
  have hwX : (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫ pullback.snd ν (locToTower R W w)) ≫
      locToVariety R W w = pullback.fst σ (pullback.fst ν (locToTower R W w)) ≫ σ ≫ ν ≫ (R.T W).toBase j := by
    have := hXsq.w
    simp only [locToVariety, Category.assoc] at this ⊢
    exact this.symm
  have hwP : pullback.snd ν (locToTower R W w) ≫ locToVariety R W w =
      pullback.fst ν (locToTower R W w) ≫ ν ≫ (R.T W).toBase j := by
    have := hPsq.w
    simp only [locToVariety, Category.assoc] at this ⊢
    exact this.symm
  have hwL : locToVariety R W w = locToTower R W w ≫ (R.T W).toBase j := by
    have := hLsq.w
    simp only [locToVariety] at this ⊢
    exact this.symm
  have hI0X : IsLocallyGeneratedByNonZeroDivisor ((extendToLocalization R W w (singularLocusIdeal R W)).comap
      (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫ pullback.snd ν (locToTower R W w))) := by
    show IsLocallyGeneratedByNonZeroDivisor
      (((Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).comap (locToVariety R W w)).comap _)
    rw [← Scheme.IdealSheafData.comap_comp, hwX]
    exact isEffectiveCartier_comap_of_stalkwise_principal hEC _ _ (fun x => by
      have := isIso_stalkMap_of_isPullback_specStalk w _ _ _ hXsq x
      exact stalkwise_principal_of_isIso_stalkMap _ (σ ≫ ν ≫ (R.T W).toBase j) _ x
        (hreg _ (specializes_of_isPullback_specStalk w _ _ _ hXsq x)).2)
  have hM : IsNormalizedBlowup (pullback.snd σ (pullback.fst ν (locToTower R W w)))
      ((localizedPushforwardIdeal R W w ν K2 s₀).comap (pullback.snd ν (locToTower R W w))) := by
    rw [hKg]
    refine hMul _ _ _ _ _ hσ' ?_
    rw [Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp]
    exact Composition.isEffectiveCartier_pow hI0X s₀
  have hptP : ∀ y : ↥(pullback ν (locToTower R W w) : Scheme), locToVariety R W w (pullback.snd ν (locToTower R W w) y) =
      (ν ≫ (R.T W).toBase j) (pullback.fst ν (locToTower R W w) y) := by
    intro y
    rw [← Scheme.Hom.comp_apply, hwP, Scheme.Hom.comp_apply]
  have hptL : ∀ x : R.localScheme W w, locToVariety R W w x = (R.T W).toBase j (locToTower R W w x) := by
    intro x
    rw [hwL, Scheme.Hom.comp_apply]
  have hsing_c0 : ∀ x : W.scheme, x ∈ (Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).support →
      x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {c0})).support := fun x hx =>
    support_ofIdeal_top_antitone (Ideal.span_singleton_le_iff_mem _ |>.2 hc0s) hx
  have ha_c0 : 0 < n' → ∀ x : W.scheme, x ∈ (Scheme.IdealSheafData.ofIdealTop 𝔞).support →
      x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {c0})).support := fun hn x hx =>
    support_ofIdeal_top_antitone (Ideal.span_singleton_le_iff_mem _ |>.2 (hc0a hn)) hx
  have hKsuppP : ∀ y : ↥(pullback ν (locToTower R W w) : Scheme),
      y ∈ ((localizedPushforwardIdeal R W w ν K2 s₀).comap (pullback.snd ν (locToTower R W w))).support →
      locToVariety R W w (pullback.snd ν (locToTower R W w) y) ∈
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {c0})).support := by
    intro y hy
    rw [hKg] at hy
    rcases mem_support_mul hy with h1 | h2
    · have h1' := mem_support_comap_iff.1 (mem_support_of_mem_support_pow h1)
      exact hsing_c0 _ (mem_support_comap_iff.1 h1')
    · rw [mem_support_comap_iff, hK2] at h2
      rcases mem_support_mul h2 with h3 | h4
      · rcases Nat.eq_zero_or_pos n' with hn | hn
        · subst hn
          simp at h3
        · rw [hptP]
          exact ha_c0 hn _ (mem_support_comap_iff.1 (mem_support_of_mem_support_pow h3))
      · rw [hptP]
        exact hsing_c0 _ (mem_support_comap_iff.1 (hKK₀ h4))
  have hKnd : IsNowhereDense ((localizedPushforwardIdeal R W w ν K2 s₀).support : Set (R.localScheme W w)) := by
    have hS := isNowhereDense_support_of_isEffectiveCartier (isEffectiveCartier_span_nonZeroDivisor W.scheme c0 hc0)
    obtain ⟨Rg, -, hRg⟩ := R.ok W
    obtain ⟨-, -, -, -, -, hRd, hRi⟩ := hRg j
    have hST := NormalizedTower.isNowhereDense_preimage_of_isIso_restrict ((R.T W).toBase j) Rg hRd
      (Scheme.IdealSheafData.support _).isClosed hS
    have hSL := hnd _ ((Scheme.IdealSheafData.support _).isClosed.preimage ((R.T W).toBase j).continuous) hST
    refine hSL.mono ?_
    intro x hx
    obtain ⟨y, rfl⟩ := NormalizedTower.surjective_of_isNormalization hg x
    have := hKsuppP y (mem_support_comap_iff.2 hx)
    rw [hptL] at this
    exact this
  obtain ⟨B, b, hb⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf _
    (localizedPushforwardIdeal R W w ν K2 s₀)
  have hb' : IsBlowupAlong b (localizedPushforwardIdeal R W w ν K2 s₀) :=
    (IntegralClosurePowers.isBlowup_definitions_agree b _).2 hb
  have hKπ : IsLocallyGeneratedByNonZeroDivisor ((localizedPushforwardIdeal R W w ν K2 s₀).comap
      (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫ pullback.snd ν (locToTower R W w))) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact Composition.isEffectiveCartier_comap_of_isNormalizedBlowup hM
  obtain ⟨ν', hν', -⟩ := hb'.2 _ _ hKπ
  obtain ⟨hgfin, hPn, U, hUd, hUi, hUpre⟩ := id hg
  have : IsFinite ν' := OfNormalization.isFinite_lift _ _ b _ hb' hM ν' hν'
  obtain ⟨U', hU'⟩ := OfNormalization.dense_preimage_lift _ _ b _ U hUd hUpre hKnd hb' hM ν' hν'
  obtain ⟨-, -, -, -, -, -, hXn, -⟩ := id hM
  have hπ : IsNormalizedBlowup (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫
      pullback.snd ν (locToTower R W w)) (localizedPushforwardIdeal R W w ν K2 s₀) :=
    ⟨B, b, ν', hb', hν', inferInstance, hXn, U', hU'⟩
  have : IsReduced (pullback σ (pullback.fst ν (locToTower R W w))) :=
    IntegralClosurePowers.isReduced_of_isNormalScheme hXn
  have hMnd : IsNowhereDense (((localizedPushforwardIdeal R W w ν K2 s₀).comap
      (pullback.snd ν (locToTower R W w))).support : Set (pullback ν (locToTower R W w) : Scheme)) :=
    (NormalizedTower.isNowhereDense_preimage_of_isIso_restrict _ U hUpre
      (Scheme.IdealSheafData.support _).isClosed hKnd).mono (fun y hy => mem_support_comap_iff.1 hy)
  obtain ⟨V, hVi, hVd, hVpre, -⟩ := Composition.exists_dense_isIso_open_of_isNormalizedBlowup hM
    (dense_compl_support_of_isNowhereDense _ hMnd)
  have he := hRN _ _ _ (pullback.snd σ (pullback.fst ν (locToTower R W w)))
    (pullback.snd ν (locToTower R W w)) hPn ⟨V, hVd, hVi, hVpre⟩
  obtain ⟨e, he_eq⟩ : ∃ e, e = Scheme.Hom.normalizationDesc
      (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫ pullback.snd ν (locToTower R W w))
      (pullback.snd σ (pullback.fst ν (locToTower R W w))) (pullback.snd ν (locToTower R W w)) rfl := ⟨_, rfl⟩
  have : IsIso e := by rw [he_eq]; exact he
  have hfromN : Scheme.Hom.fromNormalization (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫
      pullback.snd ν (locToTower R W w)) = e ≫ pullback.snd ν (locToTower R W w) := by
    rw [he_eq, Scheme.Hom.normalizationDesc_comp]
  have hXreg : ∀ x : ↥(pullback σ (pullback.fst ν (locToTower R W w)) : Scheme),
      IsRegularLocalRing ((pullback σ (pullback.fst ν (locToTower R W w))).presheaf.stalk x) := by
    intro x
    have := isIso_stalkMap_of_isPullback_specStalk w _ _ _ hXsq x
    have := (hreg _ (specializes_of_isPullback_specStalk w _ _ _ hXsq x)).1
    exact IsRegularLocalRing.of_ringEquiv
      (asIso ((pullback.fst σ (pullback.fst ν (locToTower R W w))).stalkMap x)).commRingCatIsoToRingEquiv
  have hLbg : (extendToLocalization R W w (𝔞 ^ n')).comap (pullback.snd ν (locToTower R W w)) =
      (((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.T W).toBase j)).comap
        (pullback.fst ν (locToTower R W w))) ^ n' := by
    show ((Scheme.IdealSheafData.ofIdealTop (𝔞 ^ n')).comap (locToVariety R W w)).comap _ = _
    rw [← Scheme.IdealSheafData.comap_comp, hwP, ofIdeal_top_pow, Scheme.IdealSheafData.comap_pow,
      Scheme.IdealSheafData.comap_comp]
  have hLb : IsLocallyGeneratedByNonZeroDivisor ((extendToLocalization R W w (𝔞 ^ n')).comap
      (Scheme.Hom.fromNormalization (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫
        pullback.snd ν (locToTower R W w)))) := by
    rw [hfromN, Scheme.IdealSheafData.comap_comp, hLbg, Scheme.IdealSheafData.comap_pow,
      ← Scheme.IdealSheafData.comap_comp]
    refine Composition.isEffectiveCartier_pow ?_ n'
    have hNn := NormalizedTower.isNormalScheme_of_iso (asIso e) hPn
    have hinj : ∀ t, Function.Injective ((e ≫ pullback.fst ν (locToTower R W w)).stalkMap t).hom := by
      intro t
      have := isIso_stalkMap_of_isPullback_specStalk w _ _ _ hPsq (e t)
      have : IsOpenImmersion e := inferInstance
      rw [Scheme.Hom.stalkMap_comp]
      exact (asIso ((pullback.fst ν (locToTower R W w)).stalkMap (e t)) ≪≫
        asIso (e.stalkMap t)).commRingCatIsoToRingEquiv.injective
    refine Composition.isEffectiveCartier_comap_of_dense_injective _
      (Composition.isEffectiveCartier_comap_of_isNormalizedBlowup hνp) (fun t => (hNn t).1) ?_
    convert dense_univ using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hinj t
  have hKeq : (localizedPushforwardIdeal R W w ν K2 s₀).comap
      (Scheme.Hom.fromNormalization (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫
        pullback.snd ν (locToTower R W w))) =
      (extendToLocalization R W w (𝔞 ^ n')).comap
        (Scheme.Hom.fromNormalization (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫
          pullback.snd ν (locToTower R W w))) *
      (((extendToLocalization R W w (singularLocusIdeal R W)).comap (pullback.snd ν (locToTower R W w))) ^ s₀ *
        KK₀.comap (pullback.fst ν (locToTower R W w))).comap e := by
    rw [hfromN, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp (extendToLocalization R W w _),
      ← Scheme.IdealSheafData.comap_mul]
    congr 1
    rw [hKg, hK2, hLbg, Scheme.IdealSheafData.comap_mul _ KK₀, Scheme.IdealSheafData.comap_pow, mul_left_comm]
  have hKKsupp : (((((extendToLocalization R W w (singularLocusIdeal R W)).comap
      (pullback.snd ν (locToTower R W w))) ^ s₀ * KK₀.comap (pullback.fst ν (locToTower R W w))).comap e).support :
        Set _) ⊆
      (Scheme.Hom.fromNormalization (pullback.snd σ (pullback.fst ν (locToTower R W w)) ≫
        pullback.snd ν (locToTower R W w)) ≫ R.localSchemeToSpecStalk W w) ⁻¹'
        {IsLocalRing.closedPoint (W.scheme.presheaf.stalk w)} := by
    intro x hx
    have hx' := mem_support_comap_iff.1 hx
    have key : pullback.snd ν (locToTower R W w) (e x) ∈
        (extendToLocalization R W w (singularLocusIdeal R W)).support := by
      rcases mem_support_mul hx' with h1 | h2
      · exact mem_support_comap_iff.1 (mem_support_of_mem_support_pow h1)
      · apply mem_support_comap_iff.2
        rw [hptP]
        exact mem_support_comap_iff.1 (hKK₀ (mem_support_comap_iff.1 h2))
    have hcl := support_extended_singularIdeal_subset_closedPoint R W w hw key
    rw [Set.mem_preimage, hfromN, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hcl
  have hLbinv : R.IsInvariantLocalCenter W w (extendToLocalization R W w (𝔞 ^ n')) :=
    hEI k j R W hW w (𝔞 ^ n') (fun Y hY b₁ b₂ => by rw [Ideal.map_pow, Ideal.map_pow, h𝔞 Y hY b₁ b₂])
  have hI0inv : R.IsInvariantLocalCenter W w (extendToLocalization R W w (singularLocusIdeal R W)) :=
    hEI k j R W hW w _ (fun Y hY b₁ b₂ => by
      rw [singular_locus_ideal_canonical k p j R W Y hW hY b₁, singular_locus_ideal_canonical k p j R W Y hW hY b₂])
  exact exists_invariant_ideal_of_normalized_blowup k p j R W w hw (localizedPushforwardIdeal R W w ν K2 s₀)
    (extendToLocalization R W w (𝔞 ^ n')) (extendToLocalization R W w (singularLocusIdeal R W)) _ _ _
    hπ hKnd hXreg hI0X hLb hKeq hKKsupp (fun x hx => mem_support_of_not_normal R W w x hx)
    (support_extended_singularIdeal_subset_closedPoint R W w hw) (hinv s₀) hLbinv hI0inv

end Desingularization.FunctorialResolution.LocalBlowupTower
