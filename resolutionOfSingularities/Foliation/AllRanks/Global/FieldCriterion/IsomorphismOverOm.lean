import Foliation.AllRanks.Global.FieldCriterion.ChartsAreEtaleCharts
import Foliation.AllRanks.Global.FieldCriterion.BlowupChainFacts
import Foliation.AllRanks.Global.Stages.SystemChartLocalization

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem dominates_refl (R : Subalgebra k L) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem spanIn_eq_one_of_one_mem {R : Subalgebra k L} {T : Set L} (h1 : (1 : L) ∈ T) (hT : T ⊆ (R : Set L)) :
    spanIn R T = spanIn R {1} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨x, hT hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span h1

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fracE_le_fracE_of_le {A B : Subalgebra k E} (h : A ≤ B) : Stages.fracE A ⊆ Stages.fracE B := by
  rintro x ⟨a, ha, b, hb, hb0, rfl⟩
  exact ⟨a, h ha, b, h hb, hb0, rfl⟩

theorem le_rootChart (B : Subalgebra k E) (J : Set E) (ph s : E) : B ≤ Stages.rootChart B J ph s := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J) := Algebra.subset_adjoin (Or.inl hx)
  have h1 : x ∈ (integralClosure (Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)) E).restrictScalars k := by
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J))
      (algebraMap (Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)) E ⟨x, hx'⟩))
  have h2 : x ∈ (IntermediateField.adjoin k ((B : Set E) ∪ {s})).toSubalgebra := by
    rw [IntermediateField.mem_toSubalgebra]
    exact IntermediateField.subset_adjoin k _ (Or.inl hx)
  unfold Stages.rootChart
  first
    | exact Algebra.mem_inf.2 ⟨h1, h2⟩
    | exact ⟨h1, h2⟩

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def NonEtaleLocusOver (ff : FrameData K F X π) (V : Model k K) (af : IdealSheaf k K) (Mb : DivisorList k K)
    (CS : Stages.ChartSystem k E K) : Prop :=
  ∀ R ∈ Stages.nonEtaleLocus K CS (normalizedBlowup V af), ∀ R₀ ∈ V, Dominates R R₀ → R₀ ∉ invertibleLocus V af Mb ∧ ff.IsOverResidualLocus R₀

theorem isEtaleChart_of_isResolutionOutput {V Y : Model k K} {CS : Stages.ChartSystem k E K} {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Y CS) (hS : IsResolutionOutput K F X π Y CS S) :
    ∀ i ≤ S.length, ∀ c, Stages.IsEtaleChart K (S.charts i) ((S.charts i).chart c) := by
  obtain ⟨-, hC0, hroot, -, h1p, -⟩ := hS
  intro i hi c
  have hN : Stages.IsNormalDomE ((S.charts i).chart c) := (h1p.1 i hi).2.1 c
  refine isEtaleChart_of_isNormalDomE K (S.charts i) c hN ?_
  intro a
  cases i with
  | zero =>
    have key : ∀ C : Stages.ChartFamily k E, C = CS.toChartFamily → ∀ c : C.ι, (a : E) ∈ Stages.fracE (C.chart c) := by
      rintro C rfl c
      exact fracE_of_isCoveredPair K F X π hCP c a
    exact key (S.charts 0) hC0 c
  | succ i =>
    obtain ⟨B, hB, -, ph, -, -, s, -, hBc⟩ := (hroot i (by omega)).2.1 c
    rw [hBc]
    exact fracE_le_fracE_of_le (le_rootChart B _ ph s) (hB.2.1 a)

theorem mem_resolutionSequence_of_mem_invertibleLocus (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {af : IdealSheaf k K}
    {Mb : DivisorList k K} (haf : IsCoherentIdeal V af) {CS : Stages.ChartSystem k E K} {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (R : Subalgebra k K) (hR : R ∈ invertibleLocus V af Mb) :
    ∀ i ≤ S.length, R ∈ S.coarseSpace i ∧ (i < S.length → (1 : K) ∈ S.coarseIdeal i R) := by
  have : IsAlgClosed k := h0.1
  have hEt := isEtaleChart_of_isResolutionOutput K F X π hCP hS
  obtain ⟨-, hX, -, ⟨W, hW, hVW⟩, -⟩ := hCP
  obtain ⟨hY0, -, -, -, h1p, h2, -⟩ := hS
  have hRV : R ∈ V := hR.1
  have hVv : IsNormalVariety V := isNormalVariety_of_openIn_model hX hW hVW ⟨R, hRV⟩
  have hR0 : R ∈ S.coarseSpace 0 := by
    rw [hY0]
    obtain ⟨g, -, hg⟩ := hR.2.1
    exact ((ChartProperties.normalizedBlowupChartDescription k).of_princ hVv haf hRV).2 ⟨g, hg⟩
  have hunit : ∀ i < S.length, R ∈ S.coarseSpace i → (1 : K) ∈ S.coarseIdeal i R := by
    intro i hi hRi
    by_contra h1
    obtain ⟨c, Q, hQ, hlies, hj⟩ := ((h1p.2 i hi).2.2.2.2.2 R hRi).1 h1
    have hNEc : R ∈ Stages.nonEtaleLocus K CS (S.coarseSpace 0) :=
      h2.1 i hi _ (hEt i (le_of_lt hi) c) (Stages.isSystemChart_member K _ c) Q hQ hj R hR0 hlies
    rw [hY0] at hNEc
    exact (hNE R hNEc R hRV (dominates_refl R)).1 hR
  intro i
  induction i with
  | zero => exact fun _ => ⟨hR0, fun hl => hunit 0 hl hR0⟩
  | succ i ih =>
    intro hi
    have hRi : R ∈ S.coarseSpace i := (ih (by omega)).1
    have h1 : (1 : K) ∈ S.coarseIdeal i R := hunit i (by omega) hRi
    obtain ⟨W', hW', hYW'⟩ := (h1p.1 i (by omega)).1
    have hv : IsNormalVariety (S.coarseSpace i) := isNormalVariety_of_openIn_model hX hW' hYW' ⟨R, hRi⟩
    have hc : IsCoherentIdeal (S.coarseSpace i) (S.coarseIdeal i) := (h1p.2 i (by omega)).2.1
    have hvOpen : IsOpenSubspace (S.coarseSpace i) (S.coarseSpace i) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩
    obtain ⟨hsub, hspan, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hvOpen hc hRi
    have hP : IsPrincipalAt (S.coarseIdeal i) R := ⟨1, by rw [← hspan]; exact spanIn_eq_one_of_one_mem h1 hsub⟩
    have hRi1 : R ∈ S.coarseSpace (i + 1) := by
      rw [(h1p.2 i (by omega)).2.2.1]
      exact ((ChartProperties.normalizedBlowupChartDescription k).of_princ hv hc hRi).2 hP
    exact ⟨hRi1, fun hl => hunit (i + 1) hl hRi1⟩

theorem eq_of_dominates_mem_invertibleLocus (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {af : IdealSheaf k K}
    {Mb : DivisorList k K} (haf : IsCoherentIdeal V af) {CS : Stages.ChartSystem k E K} {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (R : Subalgebra k K) (hR : R ∈ invertibleLocus V af Mb) :
    ∀ i ≤ S.length, ∀ R' ∈ S.coarseSpace i, Dominates R' R → R' = R := by
  have : IsAlgClosed k := h0.1
  intro i hi R' hR' hd
  have hRi := (mem_resolutionSequence_of_mem_invertibleLocus K F X π h0 ff haf hCP hS hNE R hR i hi).1
  obtain ⟨-, hX, -⟩ := hCP
  obtain ⟨W', hW', hYW'⟩ := (hS.2.2.2.2.1.1 i hi).1
  have hv : IsNormalVariety (S.coarseSpace i) := isNormalVariety_of_openIn_model hX hW' hYW' ⟨R, hRi⟩
  exact (ChartProperties.normalVarietyProperties k).dom_eq hv hR' hRi (isLocalSubalgebra_of_mem_variety hv hR') (dominates_refl R') hd

theorem resolutionSequence_iso_over_invertibleLocus (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {af : IdealSheaf k K}
    {Mb : DivisorList k K} (haf : IsCoherentIdeal V af) {CS : Stages.ChartSystem k E K} {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ∀ R ∈ invertibleLocus V af Mb, R ∈ S.coarseSpace S.length ∧ ∀ R' ∈ S.coarseSpace S.length, Dominates R' R → R' = R := fun R hR =>
  ⟨(mem_resolutionSequence_of_mem_invertibleLocus K F X π h0 ff haf hCP hS hNE R hR S.length le_rfl).1,
    eq_of_dominates_mem_invertibleLocus K F X π h0 ff haf hCP hS hNE R hR S.length le_rfl⟩

theorem exceptional_trivial_over_invertibleLocus (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {af : IdealSheaf k K}
    {Mb : DivisorList k K} (haf : IsCoherentIdeal V af) {CS : Stages.ChartSystem k E K} {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ∀ i < S.length, ∀ R ∈ S.coarseSpace (i + 1), (∃ R₀ ∈ invertibleLocus V af Mb, Dominates R R₀) →
      IsDivisorZeroAt (pullback (S.coarseSpace i) (S.coarseIdeal i)) R := by
  have : IsAlgClosed k := h0.1
  rintro i hi R hR ⟨R₀, hR₀, hd⟩
  have heq : R = R₀ := eq_of_dominates_mem_invertibleLocus K F X π h0 ff haf hCP hS hNE R₀ hR₀ (i + 1) (by omega) R hR hd
  subst heq
  obtain ⟨hRi, h1⟩ := mem_resolutionSequence_of_mem_invertibleLocus K F X π h0 ff haf hCP hS hNE R hR₀ i (by omega)
  have h1' := h1 hi
  obtain ⟨-, hX, -⟩ := hCP
  obtain ⟨W', hW', hYW'⟩ := (hS.2.2.2.2.1.1 i (by omega)).1
  have hv : IsNormalVariety (S.coarseSpace i) := isNormalVariety_of_openIn_model hX hW' hYW' ⟨R, hRi⟩
  have hc : IsCoherentIdeal (S.coarseSpace i) (S.coarseIdeal i) := (hS.2.2.2.2.1.2 i hi).2.1
  have hvOpen : IsOpenSubspace (S.coarseSpace i) (S.coarseSpace i) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩
  obtain ⟨hsub, -, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hvOpen hc hRi
  unfold IsDivisorZeroAt
  rw [(ChartProperties.idealSheafAxioms k).pull_at hv hRi (isLocalSubalgebra_of_mem_variety hv hRi) (dominates_refl R)]
  exact spanIn_eq_one_of_one_mem h1' hsub

end Foliation.AllRanks.Global.FieldCriterion
