import Foliation.AllRanks.Global.JoinOfModels.GluingWithoutLists
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceGluing
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceRestriction
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceBasics

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem generator_ne_zero_of_isCoherentIdeal {V : Model k K} (hV : IsNormalVariety V) {c : IdealSheaf k K} (hc : IsCoherentIdeal V c) {R : Subalgebra k K}
    (hR : R ∈ V) {g : K} (hg : c R = spanIn R {g}) : g ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA, hRA, hAV⟩ := (ChartProperties.normalVarietyProperties k).pt hV hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hc A hA hAV
  have hf : f ∈ c R := by rw [hS R hRA]; exact Submodule.subset_span hfS
  rw [hg] at hf
  obtain ⟨r, -, hr⟩ := GluingBlowupData.mem_spanIn_singleton.1 hf
  exact hf0 (by rw [hr, mul_zero])

theorem pull_generator_ne_zero {W V : Model k K} (hW : IsNormalVariety W) (hV : IsNormalVariety V) (hVW : LiesOver V W) {I : IdealSheaf k K}
    (hI : IsCoherentIdeal W I) {R : Subalgebra k K} (hR : R ∈ V) {g : K} (hg : pullback W I R = spanIn R {g}) : g ≠ 0 :=
  generator_ne_zero_of_isCoherentIdeal hV ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hV) hVW hI).1 hR hg

theorem eq_span_one_of_one_mem_rad {R : Subalgebra k K} {c : Set K} {g : K} (hg : c = spanIn R {g}) (hgR : g ∈ R)
    (h1 : (1 : K) ∈ radical R c) : c = spanIn R {1} := by
  obtain ⟨-, n, hn⟩ := h1
  rw [one_pow, hg, Seeing.spanIn_spanIn_of_le le_rfl, GluingBlowupData.mem_spanIn_singleton] at hn
  obtain ⟨r, hr, hre⟩ := hn
  rw [hg]
  show ((Submodule.span R {g} : Submodule R K) : Set K) = ((Submodule.span R {(1 : K)} : Submodule R K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact GluingBlowupData.mem_spanIn_singleton.2 ⟨g, hgR, by ring⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact GluingBlowupData.mem_spanIn_singleton.2 ⟨r, hr, hre⟩

theorem cartierQuotient_add_eq_span_pow_of_negLogIdealNorm_le {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {V : Model k K}
    (hV : IsNormalVariety V) (hVW : LiesOver V W) {X d n : IdealSheaf k K} (hX : IsFrameSupportedIdeal W β X) (hd : IsFrameSupportedIdeal W β d)
    (hn : IsFrameSupportedIdeal W β n) (N : ℕ) {R : Subalgebra k K} (hR : R ∈ V) {x s : K} (hx0 : x ≠ 0) (hs0 : s ≠ 0)
    (hx : pullback W X R = spanIn R {x}) (hs : pullback W d R = spanIn R {s})
    (hineq : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → negLogIdealNorm W (mulIdeal (powIdeal X N) d) w.pt ≤ negLogIdealNorm W n w.pt) :
    cartierQuotient W (addIdeal (mulIdeal (powIdeal X N) d) n) d R = spanIn R {x ^ N} := by
  obtain ⟨R₀, hR₀, hdm⟩ := hVW R hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV hR
  have e1 : pullback W (mulIdeal (powIdeal X N) d) R = spanIn R {x ^ N * s} := by
    rw [((ChartProperties.idealSheafAxioms k).pull_ops hW hRl ⟨R₀, hR₀, hdm⟩).1]
    refine FrameOfVariety.mulIdeal_eq_spanIn_mul ?_ hs
    rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := X) (J := X) hW hRl ⟨R₀, hR₀, hdm⟩).2.2 N]
    exact IdealExtension.powIdeal_eq_spanIn_pow hx N
  have hsub := pull_subset_of_negLogIdealNorm_le hW hβ hV hVW hn (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hX N) hd) hR e1 hineq
  have e2 : pullback W (addIdeal (mulIdeal (powIdeal X N) d) n) R = spanIn R {x ^ N * s} := by
    rw [pull_addIdeal_eq_left_of_subset hW hR₀ hRl hdm hsub, e1]
  rw [cartierQuotient_apply_eq_span_div (mul_ne_zero (pow_ne_zero _ hx0) hs0) hs0 e2 hs, mul_div_cancel_right₀ _ hs0]

theorem cartierQuotient_add_eq_span_one_of_negLogIdealNorm_eq {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {V : Model k K}
    (hV : IsNormalVariety V) (hVW : LiesOver V W) {Y d n : IdealSheaf k K} (hY : IsFrameSupportedIdeal W β Y) (hd : IsFrameSupportedIdeal W β d)
    (hn : IsFrameSupportedIdeal W β n) (N : ℕ) {R : Subalgebra k K} (hR : R ∈ V) (pd : IsPrincipalAt (pullback W d) R)
    (pn : IsPrincipalAt (pullback W n) R) (heq : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → negLogIdealNorm W n w.pt = negLogIdealNorm W d w.pt) :
    cartierQuotient W (addIdeal (mulIdeal (powIdeal Y N) d) n) d R = spanIn R {1} := by
  obtain ⟨R₀, hR₀, hdm⟩ := hVW R hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV hR
  obtain ⟨s, hs⟩ := pd
  obtain ⟨t, ht⟩ := pn
  have hs0 : s ≠ 0 := pull_generator_ne_zero hW hV hVW hd.1 hR hs
  have hnd : pullback W n R ⊆ pullback W d R := pull_subset_of_negLogIdealNorm_le hW hβ hV hVW hn hd hR hs (fun w hc => (heq w hc).ge)
  have hdn : pullback W d R ⊆ pullback W n R := pull_subset_of_negLogIdealNorm_le hW hβ hV hVW hd hn hR ht (fun w hc => (heq w hc).le)
  have end_ : pullback W n R = pullback W d R := le_antisymm hnd hdn
  have hineq : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → negLogIdealNorm W n w.pt ≤ negLogIdealNorm W (mulIdeal (powIdeal Y N) d) w.pt := by
    intro w hc
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hY _) hd, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hY, heq w hc]
    have := negLogIdealNorm_nonneg_of_isFrameSupportedIdeal hW hβ hY w
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  have hsub := pull_subset_of_negLogIdealNorm_le hW hβ hV hVW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hY N) hd) hn hR ht hineq
  have e2 : pullback W (addIdeal (mulIdeal (powIdeal Y N) d) n) R = spanIn R {s} := by
    rw [pull_addIdeal_eq_right_of_subset hW hR₀ hRl hdm hsub, end_, hs]
  rw [cartierQuotient_apply_eq_span_div hs0 hs0 e2 hs, div_self hs0]

end gen

section genE
variable {k E : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field E] [Algebra k E] {K : IntermediateField k E}

theorem isCartierOn_of_principal_ne_zero {W : Model k K} (hW : IsNormalVariety W) {D : IdealSheaf k K} (hD : IsCoherentIdeal W D)
    (hP : ∀ R ∈ W, ∃ g : K, g ≠ 0 ∧ D R = spanIn R {g}) : LocalGoodness.IsCartierOn W D := by
  intro R hR
  obtain ⟨A, hA, hRA, hAW⟩ := (ChartProperties.normalVarietyProperties k).pt hW hR
  obtain ⟨S, hSfin, -, -, hSgen⟩ := hD A hA hAW
  obtain ⟨g, hg0, hg⟩ := hP R hR
  have hRloc : IsLocalSubalgebra R := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).1
  obtain ⟨t, htS, ht0, hSt⟩ := (ChartProperties.subalgebraSpectrumProperties k).gen_of_princ hRloc hg0 ((hSgen R hRA).symm.trans hg)
  have hTR : (fun s => s / t) '' S ⊆ (R : Set K) := by
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ spanIn R {t} := by
      rw [← hSt]
      exact Submodule.subset_span hs
    unfold spanIn at hs'
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hs'
    obtain ⟨a, ha⟩ := hs'
    dsimp only
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    exact a.2
  obtain ⟨f, hfA, hfU, hTf⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hRA (hSfin.image _) hTR
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hAf, hspec⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA hfA hf0
  refine ⟨away A f, hAf, ?_, ?_, t, ht0, ?_⟩
  · rw [hspec]
    exact ⟨hRA, hfU⟩
  · rw [hspec]
    exact fun R' hR' => hAW hR'.1
  · intro R' hR'
    have hR'A : R' ∈ spec A := by
      rw [hspec] at hR'
      exact hR'.1
    have hle : away A f ≤ R' := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR').2.1
    rw [hSgen R' hR'A]
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro s hs
      have hst : s / t ∈ R' := hle (hTf ⟨s, hs, rfl⟩)
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨s / t, hst⟩, by rw [Subalgebra.smul_def, smul_eq_mul]; exact div_mul_cancel₀ s ht0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span htS

end genE

section main
variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E] {K : IntermediateField k E}

theorem gluedList_isCartierOn_gluedModel {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) (i : Fin (G.gluedList ch).length) :
    LocalGoodness.IsCartierOn (G.gluedModel ch) ((G.gluedList ch).ideal i) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hon := gluedList_isEffectiveOn_gluedModel hW hβ G hG ch hch i
  refine isCartierOn_of_principal_ne_zero hvst.1 hon.1 (fun R hR => ?_)
  obtain ⟨g, hg⟩ := (hon.2.2.1 R hR).1
  exact ⟨g, generator_ne_zero_of_isCoherentIdeal hvst.1 hon.1 hR hg, hg⟩

theorem gluedList_isDivisorZeroAt_of_one_mem_pull {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) (i : Fin (G.gluedList ch).length) :
    ∀ R ∈ G.gluedModel ch, (1 : K) ∈ pullback W β R → LocalGoodness.IsDivisorZeroAt ((G.gluedList ch).ideal i) R := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  intro R hR h1
  have hon := gluedList_isEffectiveOn_gluedModel hW hβ G hG ch hch i
  obtain ⟨g, hg⟩ := (hon.2.2.1 R hR).1
  have hgR : g ∈ R := (hon.2.2.1 R hR).2 (by rw [hg]; exact Seeing.mem_spanIn_singleton_self R g)
  exact eq_span_one_of_one_mem_rad hg hgR (hon.2.1 R hR h1)

end main

end

end Foliation.AllRanks.Global.JoinOfModels
