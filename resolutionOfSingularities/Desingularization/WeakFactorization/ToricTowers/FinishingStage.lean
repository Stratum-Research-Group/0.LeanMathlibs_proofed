import Desingularization.WeakFactorization.FinishingStage.WeightIdealSpans
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization FinishingStage

universe u

private theorem fs_le_of_dom {k K : Type u} [Field k] [Field K] [Algebra k K] {R R' : Subalgebra k K}
    (h : LogRegularModels.Dominates R' R) : R ≤ R' := by
  unfold LogRegularModels.Dominates at h
  exact h.1

private theorem fs_pullback_lift {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : LogRegularModels.Model k K} {J : LogRegularModels.IdealSheaf k K} {R0 R R' : Subalgebra k K}
    (hR0 : R0 ∈ W) (h1 : LogRegularModels.Dominates R R0) (h1' : LogRegularModels.Dominates R' R)
    (hU : ∀ R1 ∈ W, LogRegularModels.Dominates R R1 → R1 = R0)
    (hU' : ∀ R1 ∈ W, LogRegularModels.Dominates R' R1 → R1 = R0) :
    LogRegularModels.pullback W J R' = LogRegularModels.spanIn R' (LogRegularModels.pullback W J R) := by
  rw [pullback_eq_of_unique_dominated hR0 hU' (dominates_comp h1' h1),
    pullback_eq_of_unique_dominated hR0 hU h1, span_span_of_le (fs_le_of_dom h1')]

private theorem fs_principal_lift {k K : Type u} [Field k] [Field K] [Algebra k K]
    {J : LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (hle : R ≤ R')
    (hJ : J R' = LogRegularModels.spanIn R' (J R)) (hP : IsPrincipalAt J R) : IsPrincipalAt J R' := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨g, by rw [hJ, hg, span_span_of_le hle]⟩

private theorem fs_coeff_gen (k : Type u) [Field k] [PerfectField k] {K L : Type u} [Field K] [Algebra k K]
    [Field L] [Algebra k L] {S : WallSideData k K L}
    {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} {x R0 R : Subalgebra k K}
    (hAdm : S.Admissible) (hR0 : R0 ∈ T.last)
    (hR0L : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0) (hx : x ∈ S.wallSpace.space)
    (h1 : LogRegularModels.Dominates R R0) (h2 : LogRegularModels.Dominates R0 x)
    (hU : ∀ R1 ∈ T.last, LogRegularModels.Dominates R R1 → R1 = R0) (a : ToricAnchor S T r x R0) (Sg : Finset ℤ)
    (hP : ∀ w : ℕ, w < S.bound → IsPrincipalAt (pulledGradedIdeal S T Sg (w : ℤ)) R) :
    ∃ gen : ℕ → K, ∀ w : ℕ, w < S.bound →
      coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg (w : ℤ) R = LogRegularModels.spanIn R {gen w} := by
  have h : ∀ w : ℕ, w < S.bound → ∃ g : K,
      coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg (w : ℤ) R = LogRegularModels.spanIn R {g} := by
    intro w hw
    obtain ⟨g, hg⟩ := hP w hw
    refine ⟨g, ?_⟩
    rw [← pulledGradedIdeal_eq hU (fun R hR x hx hd => WallCharts.wall_ideal_local k K L S hAdm x hx R hR hd)
      hx hR0 hR0L h1 h2 a Sg (w : ℤ)]
    exact hg
  choose! gen hgen using h
  exact ⟨gen, hgen⟩

theorem finishing_stage_lift (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.DoneIdealsLift k := by
  intro K L _ _ _ _ S T r T1 done doneS T' hy hI hdone hdoneS hdd hT'
  have hV' : ∀ q, LogRegularModels.IsNormalVariety (T'.spaces q) := fun q => (hT' q).1.1
  have key : ∀ R' ∈ T'.last, (∀ J ∈ done, IsPrincipalAt J R' ∧ LogRegularModels.IsMonomialIdeal T'.lastDivisor J R') ∧
      ∀ J ∈ doneS, IsPrincipalAt J R' := by
    intro R' hR'
    obtain ⟨R, hR, hR'R, hsub, hRU', x, hx, hRx, hxU, hxU', R0, hR0, hRR0, hR0x, hR0U, hR0U', a, ha⟩ :=
      finishing_stage_data k T' hy hI hV' hR'
    have hle : R ≤ R' := fs_le_of_dom hR'R
    have hpl : ∀ (Sg : Finset ℤ) (w : ℤ), pulledGradedIdeal S T Sg w R' =
        LogRegularModels.spanIn R' (pulledGradedIdeal S T Sg w R) := fun Sg w =>
      fs_pullback_lift hR0 hRR0 hR'R hR0U hR0U'
    refine ⟨?_, ?_⟩
    · intro J hJ
      obtain ⟨Sg', w', rfl⟩ := hdone J hJ
      have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R' :=
        isPoint_of_mem_variety k (hV' (Fin.last _)) hR'
      have hrad : ∀ f ∈ T'.lastDivisor R', f ∈ LogRegularModels.radical R'
          (LogRegularModels.spanIn R' (T1.lastDivisor R)) := by
        intro f hf
        have hfR : f ∈ R' := TorusChart.CenterTransversality.ideal_subset_of_isIdeal
          (hT' (Fin.last _)).1.1 (hT' (Fin.last _)).1.2 hR' hf
        refine ⟨hfR, 1, ?_⟩
        rw [pow_one]
        exact FinishingStage.subset_spanIn R' _ (hsub hf)
      obtain ⟨hP, hM⟩ := hI.7 _ hJ R hR
      exact principal_monomial_lifts k K _ T1.lastDivisor T'.lastDivisor R R' hPt hR'R (hpl Sg' _) hrad hP hM
    · intro J hJ
      obtain ⟨Sg', hSg', hc, rfl⟩ := hdoneS J hJ
      have hne : doneS ≠ [] := List.ne_nil_of_mem hJ
      have hR0L : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0 :=
        isLocal_of_mem_variety k (hy.5 (Fin.last _)).2 hR0
      obtain ⟨gen, hgen⟩ := fs_coeff_gen k hy.1 hR0 hR0L hx hRR0 hR0x hR0U a Sg'
        (fun w hw => (hI.7 _ (hdd hne Sg' hSg' hc w hw) R hR).1)
      have hgen' : ∀ w : ℕ, w < S.bound →
          coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg' (w : ℤ) R' =
            LogRegularModels.spanIn R' {gen w} := by
        intro w hw
        rw [FinishingStage.weightIdeal_eq_span_of_le hle, hgen w hw, span_span_of_le hle]
      have eR := (FinishingStage.stageIdeal_at_ancestor Sg' a hx hR0 hRR0 hR0x ha hxU hR0U).trans
        (FinishingStage.span_pow_mul_eq_of_principal (R := R) (N := S.bound)
          (fun w : ℕ => coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg' (w : ℤ) R) gen
          (fun w : ℕ => (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap))
          hgen)
      have eR' := (FinishingStage.stageIdeal_at_ancestor Sg' a hx hR0 (dominates_comp hR'R hRR0) hR0x ha hxU' hR0U').trans
        (FinishingStage.span_pow_mul_eq_of_principal (R := R') (N := S.bound)
          (fun w : ℕ => coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg' (w : ℤ) R') gen
          (fun w : ℕ => (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap))
          hgen')
      refine fs_principal_lift hle ?_ (hI.8 _ hJ R hR)
      rw [eR', eR, span_span_of_le hle]
  exact ⟨fun J hJ R' hR' => (key R' hR').1 J hJ, fun J hJ R' hR' => (key R' hR').2 J hJ⟩

theorem sum_principalization (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.SumPrincipal k := by
  intro K L _ _ _ _ S T r T1 done doneS Sg T' hy hSg hc hI hdone hT' hP R' hR'
  have hV' : ∀ q, LogRegularModels.IsNormalVariety (T'.spaces q) := fun q => (hT' q).1.1
  obtain ⟨R, hR, hR'R, hsub, hRU', x, hx, hRx, hxU, hxU', R0, hR0, hRR0, hR0x, hR0U, hR0U', a, ha⟩ :=
    finishing_stage_data k T' hy hI hV' hR'
  have hle : R ≤ R' := fs_le_of_dom hR'R
  have hR0L : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0 :=
    isLocal_of_mem_variety k (hy.5 (Fin.last _)).2 hR0
  obtain ⟨gen, hgen⟩ := fs_coeff_gen k hy.1 hR0 hR0L hx hRR0 hR0x hR0U a Sg
    (fun w hw => (hI.7 _ (hdone w hw) R hR).1)
  have hgen' : ∀ w : ℕ, w < S.bound →
      coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg (w : ℤ) R' =
        LogRegularModels.spanIn R' {gen w} := by
    intro w hw
    rw [FinishingStage.weightIdeal_eq_span_of_le hle, hgen w hw, span_span_of_le hle]
  set b : ℕ → K := fun w : ℕ =>
    (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap) with hb
  have eR' := (FinishingStage.stageIdeal_at_ancestor Sg a hx hR0 (dominates_comp hR'R hRR0) hR0x ha hxU' hR0U').trans
    (FinishingStage.span_pow_mul_eq_of_principal (R := R') (N := S.bound)
      (fun w : ℕ => coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg (w : ℤ) R') gen b hgen')
  have eW : ∀ t : Fin S.bound, towerWeightIdeal S T r Sg t R = LogRegularModels.spanIn R {gen t ^ S.bound * b t} := by
    intro t
    exact (FinishingStage.weightIdeal_at_ancestor Sg t a hx hR0 hRR0 hR0x ha hxU hR0U).trans
      (FinishingStage.span_pow_mul_eq_of_principal_single _ (gen t) (b t) (hgen t t.2))
  obtain ⟨g, hg⟩ := hP R' hR'
  refine ⟨g, ?_⟩
  rw [← hg, pullback_eq_of_unique_dominated hR hRU' hR'R, eR']
  simp only [MonomialTowers.sumIdeal]
  rw [span_span_of_le hle]
  apply Set.Subset.antisymm
  · apply FinishingStage.spanIn_mono
    rintro f ⟨w, hw, rfl⟩
    refine Set.mem_iUnion.2 ⟨⟨w, Finset.mem_range.1 hw⟩, ?_⟩
    rw [eW]
    exact FinishingStage.subset_spanIn R _ rfl
  · apply FinishingStage.spanIn_subset_of_subset
    refine Set.iUnion_subset fun t => ?_
    rw [eW]
    refine (FinishingStage.spanIn_le_of_le hle _).trans (FinishingStage.spanIn_mono R' ?_)
    rintro f rfl
    exact ⟨t, Finset.mem_range.2 t.2, rfl⟩

end Desingularization.WeakFactorization.ToricTowers
