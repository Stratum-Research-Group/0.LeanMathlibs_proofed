import Desingularization.WeakFactorization.ToricTowers.SpanSpreading.SpanSpreading
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit MonomialSpan ChartColon Desingularization.WeakFactorization.ToricTowers.SpanSpreading

universe u

private theorem gic_dom_le {k K : Type u} [Field k] [Field K] [Algebra k K] {A B : Subalgebra k K}
    (h : LogRegularModels.Dominates A B) : B ≤ A := by
  unfold LogRegularModels.Dominates at h
  exact h.1

private theorem gic_dom_trans {k K : Type u} [Field k] [Field K] [Algebra k K] {A B C : Subalgebra k K}
    (h1 : LogRegularModels.Dominates A B) (h2 : LogRegularModels.Dominates B C) : LogRegularModels.Dominates A C := by
  unfold LogRegularModels.Dominates at *
  exact ⟨le_trans h2.1 h1.1, fun z hz => h1.2 (h2.2 hz)⟩

private theorem gic_weightIdeal_eq_span {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (hB : SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k)
    (S : WallSideData k K L) (l : ℤ) {Bl R : Subalgebra k K} {A : Set K}
    (hBlsub : LogRegularModels.spec Bl ⊆ S.wallSpace.space)
    (hAl : ∀ x' ∈ LogRegularModels.spec Bl, weightIdeal S.fieldMap S.wallSpace.charts l x' = LogRegularModels.spanIn x' A)
    (hRloc : SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hle : Bl ≤ R) :
    S.weightIdeal l R = LogRegularModels.spanIn R A := by
  obtain ⟨y, ⟨hy, hRy⟩, -⟩ := hB.centre hRloc hle
  have hyW := hBlsub hy
  have hsep := S.wallSpace.isVariety_space
  unfold LogRegularModels.IsNormalVariety at hsep
  rw [WallSideData.weightIdeal, LogRegularModels.pullback]
  unfold LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro g ⟨z, hz, hRz, hg⟩
    obtain ⟨O, hOval, hOR⟩ := hB.val_ex hRloc
    have hzy : z = y := hsep.2 z hz y hyW O hOval (gic_dom_trans hOR hRz) (gic_dom_trans hOR hRy)
    subst hzy
    rw [hAl z hy] at hg
    have h1 : g ∈ LogRegularModels.spanIn R (LogRegularModels.spanIn z A) := Submodule.subset_span hg
    rw [span_span_of_le (gic_dom_le hRz) A] at h1
    exact h1
  · rw [Submodule.span_le]
    intro a ha
    apply Submodule.subset_span
    refine ⟨y, hyW, hRy, ?_⟩
    rw [hAl y hy]
    exact Submodule.subset_span ha

theorem exists_chart_at_tower_last (k : Type u) [Field k] [PerfectField k] (hAC : GradedPiecesCoherent k) (hA : WeightIdealLocal' k)
    {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {S : WallSideData k K L}
    {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} (hH : TowerHypotheses S T r) (Ls : Finset ℤ) {R0 : Subalgebra k K}
    (hR0 : R0 ∈ T.last) :
    ∃ B, Desingularization.LogRegularModels.IsAffineChart B ∧ R0 ∈ _root_.Desingularization.LogRegularModels.spec B ∧ _root_.Desingularization.LogRegularModels.spec B ⊆ T.last ∧
      (∀ l ∈ Ls, ∃ A : Set K, A.Finite ∧ (∃ a ∈ A, a ≠ 0) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec B, S.weightIdeal l R = _root_.Desingularization.LogRegularModels.spanIn R A) ∧
      ∃ a0 : K, a0 ≠ 0 ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec B, S.weightIdeal (S.sign * S.bound) R = _root_.Desingularization.LogRegularModels.spanIn R {a0} := by
  classical
  have hB := SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨hAdm, -, -, -, hreg, -, hLies, hTor, -⟩ := hH
  unfold GradedPiecesCoherent at hAC
  unfold WeightIdealLocal' at hA
  unfold WallSideData.LiesOver at hLies
  unfold WallSideData.ToricEverywhere at hTor
  have hNV : LogRegularModels.IsNormalVariety T.last := (hreg (Fin.last T.length)).2
  unfold LogRegularModels.IsNormalVariety at hNV
  obtain ⟨⟨s, -, -, hschart, hcover⟩, -⟩ := hNV
  have hR0' : R0 ∈ ⋃ A ∈ s, LogRegularModels.spec A := by rw [← hcover]; exact hR0
  simp only [Set.mem_iUnion] at hR0'
  obtain ⟨C, hCs, hR0C⟩ := hR0'
  have hCc := hschart C hCs
  have hCsub : LogRegularModels.spec C ⊆ T.last := by
    rw [hcover]
    intro R hR
    exact Set.mem_iUnion₂.2 ⟨C, hCs, hR⟩
  obtain ⟨x, hx, hR0x⟩ := hLies R0 hR0
  have hloc := fun l => hAC K L S hAdm l x hx
  choose Bl hBlc hxBl hBlsub Al hAlfin hAl using hloc
  have hfg : ∀ l, ∃ t : Finset K, Algebra.adjoin k (t : Set K) = Bl l := by
    intro l
    have h := hBlc l
    unfold LogRegularModels.IsAffineChart at h
    exact h.1
  choose gens hgens using hfg
  have hBlx : ∀ l, Bl l ≤ x := fun l y hy => (hB.mem_local.1 hy) x (hxBl l)
  have hxR0 : x ≤ R0 := gic_dom_le hR0x
  have hTsub : ((insert (S.sign * (S.bound : ℤ)) Ls).biUnion gens : Set K) ⊆ R0 := by
    intro g hg
    rw [Finset.mem_coe, Finset.mem_biUnion] at hg
    obtain ⟨l, -, hgl⟩ := hg
    apply hxR0
    apply hBlx l
    rw [← hgens l]
    exact Algebra.subset_adjoin hgl
  obtain ⟨f, hfC, hfR0, hTf⟩ := hB.spread hR0C (Finset.finite_toSet _) hTsub
  have hf0 : f ≠ 0 := by
    have h := hfR0
    unfold LogRegularModels.IsUnitIn at h
    exact h.2.1
  obtain ⟨hB1c, hB1spec⟩ := hB.away_chart hCc hfC hf0
  have hR0B1 : R0 ∈ LogRegularModels.spec (SemistableReduction.BirationalAlgebra.away C f) := by
    rw [hB1spec]; exact ⟨hR0C, hfR0⟩
  have hB1C : LogRegularModels.spec (SemistableReduction.BirationalAlgebra.away C f) ⊆ LogRegularModels.spec C := by
    rw [hB1spec]; exact fun R hR => hR.1
  have hBlB1 : ∀ l ∈ insert (S.sign * (S.bound : ℤ)) Ls, Bl l ≤ SemistableReduction.BirationalAlgebra.away C f := by
    intro l hl
    rw [← hgens l]
    apply Algebra.adjoin_le
    intro g hg
    apply hTf
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨l, hl, hg⟩
  have weq : ∀ l ∈ insert (S.sign * (S.bound : ℤ)) Ls, ∀ R ∈ LogRegularModels.spec (SemistableReduction.BirationalAlgebra.away C f),
      S.weightIdeal l R = LogRegularModels.spanIn R (Al l) := by
    intro l hl R hR
    have hRloc := (hB.spec_iff.1 hR).1
    have hle : SemistableReduction.BirationalAlgebra.away C f ≤ R := fun y hy => (hB.mem_local.1 hy) R hR
    exact gic_weightIdeal_eq_span hB S l (hBlsub l) (hAl l) hRloc (le_trans (hBlB1 l hl) hle)
  have hR0loc := (hB.spec_iff.1 hR0C).1
  obtain ⟨W0⟩ := hTor x hx R0 hR0 hR0x
  have hAeq := hA K L S hAdm x hx R0 hR0loc hR0x (S.sign * (S.bound : ℤ))
  have hl0 : S.sign * (S.bound : ℤ) ∈ insert (S.sign * (S.bound : ℤ)) Ls := Finset.mem_insert_self _ _
  have h0 : ∃ c : K, c ≠ 0 ∧ LogRegularModels.spanIn R0 (Al (S.sign * (S.bound : ℤ))) = LogRegularModels.spanIn R0 {c} := by
    refine ⟨_, ?_, (weq _ hl0 R0 hR0B1).symm.trans (hAeq.trans W0.unit_eq)⟩
    exact Units.ne_zero _
  obtain ⟨c, hc0, hc⟩ := h0
  obtain ⟨f', hf'B1, hf'R0, hf'⟩ := SpanSpreading.exists_unit_spreading_span_eq hB hR0B1 (hAlfin _) (Set.finite_singleton c) hc
  have hf'0 : f' ≠ 0 := by
    have h := hf'R0
    unfold LogRegularModels.IsUnitIn at h
    exact h.2.1
  obtain ⟨hB2c, hB2spec⟩ := hB.away_chart hB1c hf'B1 hf'0
  refine ⟨SemistableReduction.BirationalAlgebra.away (SemistableReduction.BirationalAlgebra.away C f) f', hB2c, ?_, ?_, ?_, c, hc0, ?_⟩
  · rw [hB2spec]; exact ⟨hR0B1, hf'R0⟩
  · rw [hB2spec]
    intro R hR
    exact hCsub (hB1C hR.1)
  · intro l hl
    refine ⟨Al l, hAlfin l, ?_, ?_⟩
    · obtain ⟨g, hg, hg0⟩ := S.wallSpace.weightIdeal_ne_zero l x hx
      rw [hAl l x (hxBl l)] at hg
      by_contra hne
      push Not at hne
      exact hg0 (ChartColon.eq_zero_of_mem_span_of_forall_eq_zero hne hg)
    · intro R hR
      rw [hB2spec] at hR
      exact weq l (Finset.mem_insert_of_mem hl) R hR.1
  · intro R hR
    rw [hB2spec] at hR
    exact (weq _ hl0 R hR.1).trans (hf' R hR.1 hR.2)

theorem graded_ideal_is_ideal_sheaf_of (k : Type u) [Field k] [PerfectField k] (hAC : GradedPiecesCoherent k) (hA : WeightIdealLocal' k) : GradedIdealIsIdealSheaf k := by
  classical
  unfold GradedIdealIsIdealSheaf
  intro K L _ _ _ _ S T r hH Sg _ hSgne w
  have hB := SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hI := @SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k _ ⟨inferInstance⟩
  have hpos : 0 < S.bound := S.wallSpace.weightBound_pos
  apply hI.loc
  intro R0 hR0
  obtain ⟨B, hBc, hR0B, -, hgen, a0, ha0, hprin⟩ := exists_chart_at_tower_last k hAC hA hH Sg hR0
  choose! A hAfin hAne hAeq using hgen
  have htw : ∀ v : ℤ, ∃ T' : Set K, T'.Finite ∧ (∃ t ∈ T', t ≠ 0) ∧ ∀ R ∈ LogRegularModels.spec B,
      (∀ t ∈ T', t ^ S.bound * a0 ^ (-(S.sign * v)) ∈ R) ∧
        ∀ g, g ^ S.bound * a0 ^ (-(S.sign * v)) ∈ R → g ∈ LogRegularModels.spanIn R T' :=
    fun v => ChartColon.exists_finite_twist_generators hB hBc (zpow_ne_zero _ ha0) hpos
  choose Tv hTvfin hTvne hTv using htw
  have hne : ∃ t ∈ ⋃ l ∈ Sg, Set.image2 (· * ·) (A l) (Tv (w - l)), t ≠ 0 := by
    obtain ⟨l, hl⟩ := hSgne
    obtain ⟨a, ha, ha0'⟩ := hAne l hl
    obtain ⟨t, ht, ht0⟩ := hTvne (w - l)
    exact ⟨a * t, Set.mem_iUnion₂.2 ⟨l, hl, Set.mem_image2_of_mem ha ht⟩, mul_ne_zero ha0' ht0⟩
  obtain ⟨S', -, hS'B, hS'ne, hS'eq⟩ := ChartColon.exists_finite_colon_generators hB hBc (hTvfin w) hne
  have hGen : ∀ R ∈ LogRegularModels.spec B, gradedIdealSum S.weightIdeal S.bound S.sign Sg w R = LogRegularModels.spanIn R S' := by
    intro R hR
    have hWS : ∀ v, weightedSections (S.weightIdeal (S.sign * (S.bound : ℤ))) S.bound S.sign v R =
        {g | g ^ S.bound * a0 ^ (-(S.sign * v)) ∈ R} :=
      fun v => ChartColon.twist_ideal_eq_of_principal ha0 (hprin R hR)
    have hM : LogRegularModels.spanIn R {h | ∃ l ∈ Sg, ∃ a ∈ S.weightIdeal l R,
        ∃ g' ∈ weightedSections (S.weightIdeal (S.sign * (S.bound : ℤ))) S.bound S.sign (w - l) R, h = a * g'} =
        LogRegularModels.spanIn R (⋃ l ∈ Sg, Set.image2 (· * ·) (A l) (Tv (w - l))) := by
      unfold LogRegularModels.spanIn
      congr 1
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro h ⟨l, hl, a, ha, g', hg', rfl⟩
        rw [hAeq l hl R hR] at ha
        rw [hWS] at hg'
        have hg'' : g' ∈ LogRegularModels.spanIn R (Tv (w - l)) := (hTv (w - l) R hR).2 g' hg'
        have hmem := SpanSpreading.mul_mem_span_mul_set ha hg''
        have hsub : Set.image2 (· * ·) (A l) (Tv (w - l)) ⊆ ⋃ l ∈ Sg, Set.image2 (· * ·) (A l) (Tv (w - l)) :=
          fun z hz => Set.mem_iUnion₂.2 ⟨l, hl, hz⟩
        exact Submodule.span_mono hsub hmem
      · rw [Submodule.span_le]
        intro h hh
        obtain ⟨l, hl, hh⟩ := Set.mem_iUnion₂.1 hh
        obtain ⟨a, ha, t, ht, rfl⟩ := hh
        apply Submodule.subset_span
        refine ⟨l, hl, a, ?_, t, ?_, rfl⟩
        · rw [hAeq l hl R hR]
          exact Submodule.subset_span ha
        · rw [hWS]
          exact (hTv (w - l) R hR).1 t ht
    rw [gradedIdealSum, hM, ← hS'eq R hR]
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hfR, hf⟩
      refine ⟨hfR, fun t ht => hf t ?_⟩
      rw [hWS]
      exact (hTv w R hR).1 t ht
    · rintro ⟨hfR, hf⟩
      refine ⟨hfR, fun g hg => SpanSpreading.mul_mem_span_of_forall hf ((hTv w R hR).2 g ?_)⟩
      rw [hWS] at hg
      exact hg
  refine ⟨B, S', hBc, hR0B, ?_, hS'ne⟩
  unfold SemistableReduction.BirationalAlgebra.IsGeneratedOn
  exact ⟨hS'B, hGen⟩

end Desingularization.WeakFactorization.ToricTowers
