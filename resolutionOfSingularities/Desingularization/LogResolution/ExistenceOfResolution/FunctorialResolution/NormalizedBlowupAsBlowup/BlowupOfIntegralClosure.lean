import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.LocallyPrincipalComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.UniformExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPullback.PrincipalChartCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NoetherianCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.EventualPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationBlowupOfPowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupOfIntegralClosure
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isBlowup_comp_iso {X X' Y : Scheme.{u}} {π : X' ⟶ X} (e : X ≅ Y) {I : Y.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (I.comap e.hom)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (π ≫ e.hom) I := by
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]; exact h.1
  · intro W g hg
    have hge : (g ≫ e.inv) ≫ e.hom = g := by simp
    have hg' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((I.comap e.hom).comap (g ≫ e.inv)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hge]; exact hg
    obtain ⟨h0, hh0, huniq⟩ := h.2 W (g ≫ e.inv) hg'
    refine ⟨h0, by show h0 ≫ π ≫ e.hom = g; rw [← Category.assoc, hh0, hge], fun h1 hh1 => huniq h1 ?_⟩
    have hh1' : h1 ≫ π ≫ e.hom = g := hh1
    show h1 ≫ π = g ≫ e.inv
    rw [← hh1']; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isReduced_of_isNormalScheme {X : Scheme.{u}} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := (h x).1; infer_instance
  exact isReduced_of_isReduced_stalk X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNormalizedBlowup_of_isBlowup_of_normal {S W : Scheme.{u}} (π : W ⟶ S) (I : S.IdealSheafData) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I)
    (hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I := by
  refine ⟨W, π, 𝟙 W, h, Category.id_comp _, inferInstance, hn, ⊤, ?_, inferInstance, ?_⟩
  · simp
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.exists_isBlowup_pow_of_isNormalizedBlowup (hNI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIsoOfNormalizedBlowup.{u}) (hIP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIdealPowerEqIntegralClosure.{u}) {S W : Scheme.{u}} [IsNoetherian S] (π : W ⟶ S)
    (K : S.IdealSheafData) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme S) (hK : IsNowhereDense (K.support : Set S)) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K) :
    ∃ e₀ : ℕ, ∀ e ≥ e₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (((K.comap π) ^ e).map π) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isReduced_of_isNormalScheme hS
  obtain ⟨hqc, hqs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.quasiCompact_and_quasiSeparated_of_isNormalizedBlowup h
  have hiso : IsIso π.fromNormalization := hNI S W π K hS hK h
  obtain ⟨d₀, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.normalizationBlowupIntegralClosurePow S W π K hK h
  refine ⟨d₀, fun e he => ?_⟩
  obtain ⟨J', hJ', hbl⟩ := hd e he
  have hJeq : J' = ((K.comap π) ^ e).map π.toNormalization := by
    ext1
    funext V
    exact SetLike.coe_injective ((hJ' V).trans (hIP S W π K hK h e V).symm)
  subst hJeq
  have hm : ((K.comap π) ^ e).map π =
      ((((K.comap π) ^ e).map π.toNormalization).map π.fromNormalization) := by
    rw [← Scheme.IdealSheafData.map_comp, Scheme.Hom.toNormalization_fromNormalization]
  have hc : (((K.comap π) ^ e).map π).comap (asIso π.fromNormalization).hom =
      ((K.comap π) ^ e).map π.toNormalization := by
    rw [hm]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.comap_map_of_isClosedImmersion _ _
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isBlowup_comp_iso (asIso π.fromNormalization) (hc ▸ hbl)
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.normalizedBlowupThenBlowup_of_integralClosure (hNI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIsoOfNormalizedBlowup.{u}) (hIP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIdealPowerEqIntegralClosure.{u}) (hPN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.PreimageNowhereDenseUnderNormalizedBlowup.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizedBlowupThenBlowupIsBlowup.{u} := by
  intro X Y₁ Y _ π₁ π I J Z hX hZc hZnd hIZ hJZ hNBl hbl hY
  have hred : IsReduced X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isReduced_of_isNormalScheme hX
  have hInd : IsNowhereDense (I.support : Set X) := hZnd.mono hIZ
  have hJnd : IsNowhereDense (J.support : Set Y₁) := (hPN X Y₁ π₁ I Z hred hZc hZnd hIZ hNBl).mono hJZ
  have hprop : IsProper π₁ := by
    obtain ⟨B, b, ν, hb, hνb, hfin, -⟩ := hNBl
    have : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf (I := I) hb
    have : IsFinite ν := hfin
    rw [← hνb]; infer_instance
  obtain ⟨e₀, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.exists_isBlowup_pow_of_isNormalizedBlowup hNI hIP π₁ I hX hInd hNBl
  obtain ⟨k₀, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.pullback_eventually_pow_mul X Y₁ π₁ I ⊤ hInd (fun x _ => hX x) (by simp) hNBl
  obtain ⟨e, hee₀, hek₀⟩ : ∃ e, e₀ ≤ e ∧ k₀ ≤ e := ⟨max e₀ k₀, le_max_left _ _, le_max_right _ _⟩
  have hbl₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ (((I.comap π₁) ^ e).map π₁) := he e hee₀
  have hpull : (((I.comap π₁) ^ e).map π₁).comap π₁ = (I.comap π₁) ^ e := by
    have := hk e hek₀
    have hKd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I ⊤ e = ((I.comap π₁) ^ e).map π₁ := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul
      rw [Scheme.IdealSheafData.mul_top]
      rfl
    rw [hKd, Scheme.IdealSheafData.mul_top] at this
    exact this
  have hI₁Z : ((((I.comap π₁) ^ e).map π₁).support : Set X) ⊆ Z := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.support_map_subset _ _ _ hZc
    intro x hx
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.support_pow_le _ _ hx
    rw [Scheme.IdealSheafData.support_comap] at h1
    exact hIZ h1
  have hBC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeOfBlowupsIsBlowup.{u} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.blowup_comp_of_comap_of_stable _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.comap_kernel_of_pow_mul_eq _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.kernel_of_pow_mul_stable
  obtain ⟨d₀, hd⟩ := hBC X Y₁ Y π₁ π (((I.comap π₁) ^ e).map π₁) J hred (hZnd.mono hI₁Z) hJnd hbl₁ hbl
  obtain ⟨d₁, hd1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.comap_kernel_of_pow_mul_eq X Y₁ π₁ (((I.comap π₁) ^ e).map π₁) J hred (hZnd.mono hI₁Z) hbl₁
  obtain ⟨d, hdd₀, hdd₁⟩ : ∃ d, d₀ ≤ d ∧ d₁ ≤ d := ⟨max d₀ d₁, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, hK_def⟩ : ∃ K : X.IdealSheafData, K = ((((((I.comap π₁) ^ e).map π₁).comap π₁) ^ d * J).map π₁) :=
    ⟨_, rfl⟩
  have hblK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (π ≫ π₁) K := by rw [hK_def]; unfold Scheme.IdealSheafData.map; exact hd d hdd₀
  have hKpull : K.comap π₁ = ((((I.comap π₁) ^ e).map π₁).comap π₁) ^ d * J := by
    rw [hK_def]; unfold Scheme.IdealSheafData.map; exact hd1 d hdd₁
  have hKZ : (K.support : Set X) ⊆ Z := by
    rw [hK_def]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.support_map_subset π₁ _ _ hZc
    intro x hx
    rw [Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.support_pow_le _ _ hx
      rw [Scheme.IdealSheafData.support_comap] at h1
      exact hI₁Z h1
    · exact hJZ hx
  have hNK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (π ≫ π₁) K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNormalizedBlowup_of_isBlowup_of_normal _ _ hblK hY
  obtain ⟨f₀, hf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.exists_isBlowup_pow_of_isNormalizedBlowup hNI hIP (π ≫ π₁) K hX (hZnd.mono hKZ) hNK
  refine ⟨e * d, f₀, ?_⟩
  have hc : K.comap (π ≫ π₁) = (I.comap (π ≫ π₁)) ^ (e * d) * J.comap π := by
    rw [Scheme.IdealSheafData.comap_comp, hKpull, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, hpull, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      ← Scheme.IdealSheafData.comap_comp, pow_mul]
  rw [← hc]
  exact hf f₀ le_rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupOfIntegralClosure
