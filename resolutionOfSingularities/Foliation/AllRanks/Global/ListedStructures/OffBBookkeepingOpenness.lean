import Foliation.AllRanks.Global.ListedStructures.CompositeValuationRing
import Foliation.AllRanks.Global.ListedStructures.StagesWithBetaIdeal

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Classical

universe u

section res
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem dominates_trans' {a b c : Subalgebra k K} (hab : Dominates a b) (hbc : Dominates b c) : Dominates a c :=
  ⟨hbc.1.trans hab.1, fun _ hx => hab.2 (hbc.2 hx)⟩

theorem principal_of_one_mem {W : Model k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) (h1 : (1 : K) ∈ J R) : IsPrincipalAt J R := by
  refine ⟨1, ?_⟩
  rw [← Seeing.spanIn_isCoherentIdeal_eq hW hJ hR]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨x, Seeing.isCoherentIdeal_subset hW hJ hR hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span h1

theorem mem_of_not_overB_bIdeal {W : Model k K} (hW : IsNormalVariety W) {β J J' : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hJ : IsFrameSupportedIdeal W β J)
    (hJ' : IsFrameSupportedIdeal W β J') {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) (h1 : (1 : K) ∈ pullback W β R) :
    R ∈ W ∧ R ∈ normalizedBlowup W J' := by
  have hnb := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1
  obtain ⟨R₀, hR₀, hd⟩ := hnb.2.1.1 R hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hnb.1 hR
  have h1₀ : (1 : K) ∈ β R₀ := Seeing.one_mem_of_one_mem_pull hW hβ hR₀ hRl hd h1
  have hR₀n : R₀ ∈ normalizedBlowup W J :=
    ((ChartProperties.normalizedBlowupChartDescription k).of_princ hW hJ.1 hR₀).2 (principal_of_one_mem hW hJ.1 hR₀ (Seeing.one_mem_of_isCosupportedIn hW hJ.1 hJ.2 hR₀ h1₀))
  have heq : R = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hnb.1 hR hR₀n hRl ⟨le_rfl, subset_rfl⟩ hd
  subst heq
  exact ⟨hR₀, ((ChartProperties.normalizedBlowupChartDescription k).of_princ hW hJ'.1 hR₀).2
    (principal_of_one_mem hW hJ'.1 hR₀ (Seeing.one_mem_of_isCosupportedIn hW hJ'.1 hJ'.2 hR₀ h1₀))⟩

theorem generalization_step_offB {W : Model k K} (hW : IsNormalVariety W) {β J₀ J₁ : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hJ₀ : IsFrameSupportedIdeal W β J₀)
    (hJ₁ : IsFrameSupportedIdeal W β J₁) {V₁ S₀ : Model k K} (hV₁o : IsOpenSubspace V₁ (normalizedBlowup W J₁)) (hS₀ : S₀ ⊆ normalizedBlowup W J₀)
    (ht : ∀ w : AnalyticFrameLocus W β, w ∈ tube W β S₀ → w ∈ tube W β V₁)
    {R η : Subalgebra k K} (hR : R ∈ S₀) (hRB : (1 : K) ∉ pullback W β R) (hη : η ∈ normalizedBlowup W J₀)
    (hηB : (1 : K) ∈ pullback W β η) (hle : R ≤ η) : η ∈ V₁ := by
  have hW₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1
  have hW₁ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₁.1
  have hI : IsCoherentIdeal (normalizedBlowup W J₀) (pullback W J₁) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₀.1) hW₀.2.1.1 hJ₁.1).1
  have hI' : IsCoherentIdeal (normalizedBlowup W J₁) (pullback W J₀) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₁.1) hW₁.2.1.1 hJ₀.1).1
  have hW₂ := (ChartProperties.normalizedBlowupChartDescription k).var hW₀.1 hI
  have hW₂' := (ChartProperties.normalizedBlowupChartDescription k).var hW₁.1 hI'
  have hm := (ChartProperties.normalizedBlowupProperties k).mul hW hJ₀.1 hJ₁.1
  have hm' := (ChartProperties.normalizedBlowupProperties k).mul hW hJ₁.1 hJ₀.1
  have hW₂eq : normalizedBlowup (normalizedBlowup W J₀) (pullback W J₁) = normalizedBlowup (normalizedBlowup W J₁) (pullback W J₀) := hm.1.symm.trans (hm.2.trans hm'.1)
  have hO21 : LiesOver (normalizedBlowup (normalizedBlowup W J₀) (pullback W J₁)) (normalizedBlowup W J₁) := hW₂eq ▸ hW₂'.2.1.1
  have hO20 : LiesOver (normalizedBlowup (normalizedBlowup W J₀) (pullback W J₁)) (normalizedBlowup W J₀) := hW₂.2.1.1
  have hO2W : LiesOver (normalizedBlowup (normalizedBlowup W J₀) (pullback W J₁)) W := Seeing.over_trans hO20 hW₀.2.1.1
  have hRW₀ : R ∈ normalizedBlowup W J₀ := hS₀ hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hW₀.1 hRW₀
  have hηl : IsLocalSubalgebra η := Seeing.isLocalSubalgebra_of_mem_isVariety hW₀.1 hη

  have hηW₂ : η ∈ normalizedBlowup (normalizedBlowup W J₀) (pullback W J₁) := by
    obtain ⟨η₀, hη₀, hd⟩ := hW₀.2.1.1 η hη
    have h1₀ : (1 : K) ∈ β η₀ := Seeing.one_mem_of_one_mem_pull hW hβ hη₀ hηl hd hηB
    have h1J : (1 : K) ∈ J₁ η₀ := Seeing.one_mem_of_isCosupportedIn hW hJ₁.1 hJ₁.2 hη₀ h1₀
    have h1p : (1 : K) ∈ pullback W J₁ η := Submodule.subset_span ⟨η₀, hη₀, hd, h1J⟩
    exact ((ChartProperties.normalizedBlowupChartDescription k).of_princ hW₀.1 hI hη).2 (principal_of_one_mem hW₀.1 hI hη h1p)
  have hηW₁ : η ∈ normalizedBlowup W J₁ := (mem_of_not_overB_bIdeal hW hβ hJ₀ hJ₁ hη hηB).2

  obtain ⟨V, hVv, hVd⟩ : ∃ V : Subalgebra k K, IsValuationSubalgebra V ∧ Dominates V η := by
    by_cases hηt : η = ⊤
    · subst hηt
      exact ⟨⊤, fun x => Or.inl Algebra.mem_top, le_rfl, subset_rfl⟩
    · obtain ⟨V, hVv, -, hVd⟩ := (ChartProperties.valuativeCriterion k).dvr (Seeing.isPoint_of_mem_isVariety hW₀.1 hη) hηt
      exact ⟨V, hVv, hVd⟩
  obtain ⟨O, hOv, hOV, hOd⟩ := exists_valuation_dominates_le hRl hVv (hle.trans hVd.1)

  obtain ⟨y', hy', hOy'⟩ := hW₂.2.1.2 O hOv ⟨R, hRW₀, hOd⟩
  have hy'l : IsLocalSubalgebra y' := Seeing.isLocalSubalgebra_of_mem_isVariety hW₂.1 hy'
  have hdy'R : Dominates y' R := by
    obtain ⟨z₀, hz₀, hdz⟩ := hO20 y' hy'
    have : z₀ = R := hW₀.1.2 z₀ hz₀ R hRW₀ O hOv (dominates_trans' hOy' hdz) hOd
    exact this ▸ hdz
  have hy'B : (1 : K) ∉ pullback W β y' := by
    intro h1
    obtain ⟨R₀', hR₀', hd'⟩ := hO2W y' hy'
    have h1₀ : (1 : K) ∈ β R₀' := Seeing.one_mem_of_one_mem_pull hW hβ hR₀' hy'l hd' h1
    obtain ⟨R₀'', hR₀'', hd''⟩ := hW₀.2.1.1 R hRW₀
    have : R₀'' = R₀' := (ChartProperties.normalVarietyProperties k).dom_eq hW hR₀'' hR₀' hy'l (dominates_trans' hdy'R hd'') hd'
    subst this
    exact hRB (Submodule.subset_span ⟨R₀'', hR₀'', hd'', h1₀⟩)

  obtain ⟨w, hwt, hc⟩ := (ChartProperties.valuativeCriterion k).ex (Seeing.isPoint_of_mem_isVariety hW₂.1 hy')
  obtain ⟨w', hw', s, hs, hpow, hc'⟩ := Seeing.exists_isRpow_mem_analyticFrameSet_centre hW hβ hO2W hy' hy'B hwt hc
  let wl : AnalyticFrameLocus W β := ⟨w', hw'⟩
  obtain ⟨R₁, hR₁, hc₁⟩ := ht wl ⟨R, hR, Seeing.centre_of_dominates hc' hdy'R⟩
  obtain ⟨z₁, hz₁, hdz₁⟩ := hO21 y' hy'
  have hz₁eq : z₁ = R₁ := (ChartProperties.valuationPointAxioms k).cen_uniq hW₁.1 hz₁ (hV₁o.1 hR₁) (Seeing.centre_of_dominates hc' hdz₁) hc₁
  have hP₁ := ((ChartProperties.normalVarietyProperties k).preim hW₂.1 hW₁.1 hO21 hV₁o).1
  have hy'P : y' ∈ {R' ∈ normalizedBlowup (normalizedBlowup W J₀) (pullback W J₁) | ∃ R ∈ V₁, Dominates R' R} :=
    ⟨hy', R₁, hR₁, hz₁eq ▸ hdz₁⟩
  obtain ⟨A₂, -, hy'A₂, hA₂P⟩ := hP₁.2 y' hy'P
  have hA₂le : A₂ ≤ y' := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hy'A₂).2.1
  obtain ⟨z, ⟨hzA, hVz⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre (AwaySubalgebras.isLocalSubalgebra_of_isValuationSubalgebra hVv) (hA₂le.trans (hOy'.1.trans hOV))
  have hzη : z = η := hW₂.1.2 z (hA₂P hzA).1 η hηW₂ V hVv hVz hVd
  obtain ⟨-, R₁', hR₁', hdη⟩ := hA₂P (hzη ▸ hzA)
  have : η = R₁' := (ChartProperties.normalVarietyProperties k).dom_eq hW₁.1 hηW₁ (hV₁o.1 hR₁') hηl ⟨le_rfl, subset_rfl⟩ hdη
  exact this ▸ hR₁'

theorem exists_open_nbhd_offB {W : Model k K} (hW : IsNormalVariety W) {β J₀ J₁ : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hJ₀ : IsFrameSupportedIdeal W β J₀)
    (hJ₁ : IsFrameSupportedIdeal W β J₁) {V₁ : Model k K} (hV₁o : IsOpenSubspace V₁ (normalizedBlowup W J₁)) {R : Subalgebra k K}
    (hR : R ∈ normalizedBlowup W J₀) (hRB : (1 : K) ∈ pullback W β R) (hRV : R ∈ V₁) :
    ∃ N : Model k K, IsOpenSubspace N (normalizedBlowup W J₀) ∧ R ∈ N ∧ ∀ R' ∈ N, (1 : K) ∈ pullback W β R' ∧ R' ∈ V₁ := by
  have hW₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1
  have hW₁ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₁.1
  have hβ0 : IsCoherentIdeal (normalizedBlowup W J₀) (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₀.1) hW₀.2.1.1 hβ).1
  have hU0 := ((ChartProperties.idealSheafAxioms k).unit_open (FrameOfVariety.isOpenIn_self hW₀.1) hβ0).1
  obtain ⟨A₁, hA₁, hRA₁, hA₁V⟩ := hV₁o.2 R hRV
  have hab := ((ChartProperties.normalVarietyProperties k).above hW₀.1 hA₁.1).1
  refine ⟨_, (ChartProperties.normalVarietyProperties k).inter hU0 hab, ⟨⟨hR, hRB⟩, hR, ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA₁).2.1⟩, ?_⟩
  rintro R' ⟨⟨hR'W, hR'B⟩, -, hA₁R'⟩
  refine ⟨hR'B, hA₁V ?_⟩
  exact (ChartProperties.normalVarietyProperties k).chart_mem hW₁.1 (hA₁V.trans hV₁o.1) (mem_of_not_overB_bIdeal hW hβ hJ₀ hJ₁ hR'W hR'B).2 hA₁R'

theorem overBOrCommon_isOpenIn_side {W : Model k K} (hW : IsNormalVariety W) {β J₀ J₁ : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hJ₀ : IsFrameSupportedIdeal W β J₀)
    (hJ₁ : IsFrameSupportedIdeal W β J₁) {V₀ V₁ : Model k K} (hV₀o : IsOpenSubspace V₀ (normalizedBlowup W J₀)) (hV₁o : IsOpenSubspace V₁ (normalizedBlowup W J₁))
    {p : IdealQuotientPresentation k K} (hs : SeesPresentation W β V₀ p)
    (ht : ∀ w : AnalyticFrameLocus W β, w ∈ tube W β (effectiveLocus W p V₀) → w ∈ tube W β V₁) :
    IsOpenSubspace {R | R ∈ effectiveLocus W p V₀ ∧ ((1 : K) ∉ pullback W β R ∨ R ∈ V₁)} (effectiveLocus W p V₀) := by
  have hW₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1
  have hS₀o : IsOpenSubspace (effectiveLocus W p V₀) (normalizedBlowup W J₀) := GluingBlowupData.isOpenIn_posPart hW hW₀.1 hW₀.2.1.1 hV₀o hs
  have hS₀ : effectiveLocus W p V₀ ⊆ normalizedBlowup W J₀ := hS₀o.1
  have hβ0 : IsCoherentIdeal (normalizedBlowup W J₀) (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₀.1) hW₀.2.1.1 hβ).1
  have hU0 := ((ChartProperties.idealSheafAxioms k).unit_open (FrameOfVariety.isOpenIn_self hW₀.1) hβ0).1
  refine ⟨fun R hR => hR.1, ?_⟩
  intro R hR
  by_cases hRB : (1 : K) ∈ pullback W β R
  · have hRV₁ : R ∈ V₁ := hR.2.resolve_left (not_not.2 hRB)
    obtain ⟨N, hNo, hRN, hN⟩ := exists_open_nbhd_offB hW hβ hJ₀ hJ₁ hV₁o (hS₀ hR.1) hRB hRV₁
    obtain ⟨A, hA, hRA, hAN⟩ := ((ChartProperties.normalVarietyProperties k).inter hS₀o hNo).2 R ⟨hR.1, hRN⟩
    exact ⟨A, hA, hRA, fun R' hR' => ⟨(hAN hR').1, Or.inr (hN R' (hAN hR').2).2⟩⟩
  · obtain ⟨A₀, hA₀, hRA₀, hA₀S⟩ := hS₀o.2 R hR.1
    by_contra hno
    have hU : ∀ R' ∈ spec A₀, R' ∈ {R' : Subalgebra k K | (1 : K) ∈ pullback W β R'} →
        ∃ f ∈ A₀, IsUnitIn R' f ∧ spec (away A₀ f) ⊆ {R' : Subalgebra k K | (1 : K) ∈ pullback W β R'} := by
      intro R' hR'A hR'U
      obtain ⟨f, hf, hu, hsub⟩ := (ChartProperties.normalVarietyProperties k).basis hU0 ⟨hS₀ (hA₀S hR'A), hR'U⟩ hA₀ hR'A
      exact ⟨f, hf, hu, fun R'' hR'' => (hsub hR'').2⟩
    have hG : ∀ R' ∈ spec A₀, R' ∈ {R' : Subalgebra k K | (1 : K) ∈ pullback W β R' ∧ R' ∈ V₁} →
        ∃ f ∈ A₀, IsUnitIn R' f ∧ spec (away A₀ f) ⊆ {R' : Subalgebra k K | (1 : K) ∈ pullback W β R' ∧ R' ∈ V₁} := by
      intro R' hR'A hR'G
      obtain ⟨N, hNo, hR'N, hN⟩ := exists_open_nbhd_offB hW hβ hJ₀ hJ₁ hV₁o (hS₀ (hA₀S hR'A)) hR'G.1 hR'G.2
      obtain ⟨f, hf, hu, hsub⟩ := (ChartProperties.normalVarietyProperties k).basis hNo hR'N hA₀ hR'A
      exact ⟨f, hf, hu, fun R'' hR'' => hN R'' (hsub hR'')⟩
    have hcl : ∀ f ∈ A₀, IsUnitIn R f → ∃ R' ∈ spec (away A₀ f),
        R' ∈ {R' : Subalgebra k K | (1 : K) ∈ pullback W β R'} ∧
        R' ∉ {R' : Subalgebra k K | (1 : K) ∈ pullback W β R' ∧ R' ∈ V₁} := by
      intro f hf hu
      by_contra hne
      push Not at hne
      apply hno
      have hch := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA₀ hf hu.2.1
      refine ⟨away A₀ f, hch.1, by rw [hch.2]; exact ⟨hRA₀, hu⟩, fun R' hR' => ?_⟩
      have hR'A : R' ∈ spec A₀ := by rw [hch.2] at hR'; exact hR'.1
      refine ⟨hA₀S hR'A, ?_⟩
      by_cases h1 : (1 : K) ∈ pullback W β R'
      · exact Or.inr (hne R' hR' h1).2
      · exact Or.inl h1
    obtain ⟨η, hηA, hηU, hηG, hle⟩ := exists_generalization_in_chart hA₀ hU hG hRA₀ hcl
    exact hηG ⟨hηU, generalization_step_offB hW hβ hJ₀ hJ₁ hV₁o hS₀ ht hR.1 hRB (hS₀ (hA₀S hηA)) hηU hle⟩

end res

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem offBOpenness_of_betaIdeal (hβI : FrameReducedIdealIsIdeal.{u}) : CutLociAreOpen K F X π := by
  intro hS ff G
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  obtain ⟨hJ₀, hs₀, -⟩ := G.listedStructure₀
  obtain ⟨hJ₁, hs₁, -⟩ := G.listedStructure₁
  have hV₀o : IsOpenSubspace G.V₀ (normalizedBlowup ff.model G.ideal₀) := (hs₀.2.2.1.1 hs₀.1).2.1
  have hV₁o : IsOpenSubspace G.V₁ (normalizedBlowup ff.model G.ideal₁) := (hs₁.2.2.1.1 hs₁.1).2.1
  have t7₀ := (strongSeeingSplits k K ff.model ff.β hW hβ _ G.V₀ ⟨_, hJ₀, rfl⟩ hV₀o G.pχ G.pχm G.seeχ₀).2.2
  have t7₁ := (strongSeeingSplits k K ff.model ff.β hW hβ _ G.V₁ ⟨_, hJ₁, rfl⟩ hV₁o G.pχ G.pχm G.seeχ₁).2.2
  rw [G.χ_fn] at t7₀ t7₁
  have ht₀ : ∀ w : AnalyticFrameLocus ff.model ff.β, w ∈ tube ff.model ff.β (effectiveLocus ff.model G.pχ G.V₀) → w ∈ tube ff.model ff.β G.V₁ := by
    intro w hw
    rw [t7₀] at hw
    have h1 : w ∈ tube ff.model ff.β (effectiveLocus ff.model G.pχ G.V₁) := by
      rw [t7₁]; exact ⟨interior_subset (G.χ_sub hw.2).2, hw.2⟩
    obtain ⟨R, hR, hc⟩ := h1
    exact ⟨R, hR.1, hc⟩
  have ht₁ : ∀ w : AnalyticFrameLocus ff.model ff.β, w ∈ tube ff.model ff.β (effectiveLocus ff.model G.pχ G.V₁) → w ∈ tube ff.model ff.β G.V₀ := by
    intro w hw
    rw [t7₁] at hw
    have h1 : w ∈ tube ff.model ff.β (effectiveLocus ff.model G.pχ G.V₀) := by
      rw [t7₀]; exact ⟨interior_subset (G.χ_sub hw.2).1, hw.2⟩
    obtain ⟨R, hR, hc⟩ := h1
    exact ⟨R, hR.1, hc⟩
  exact ⟨overBOrCommon_isOpenIn_side hW hβ hJ₀ hJ₁ hV₀o hV₁o G.seeχ₀.1 ht₀, overBOrCommon_isOpenIn_side hW hβ hJ₁ hJ₀ hV₁o hV₀o G.seeχ₁.1 ht₁⟩

theorem offBOpenness : CutLociAreOpen K F X π := offBOpenness_of_betaIdeal K F X π FieldCriterion.frameReducedIdealIsIdeal_holds

theorem offBBookkeeping : OffBBookkeeping K F X π := offBBookkeeping_of_cutLociAreOpen K F X π (offBOpenness K F X π)

end Foliation.AllRanks.Global.ListedStructures
