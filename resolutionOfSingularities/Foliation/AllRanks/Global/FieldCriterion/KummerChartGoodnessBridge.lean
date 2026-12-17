import Foliation.AllRanks.Global.FieldCriterion.KummerChartEtaleOffZ
import Foliation.Compat.Families.PointsOfLocalization

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

section GenL

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_notMem_mul_mem_ideal_span_of_mem_span_locAt {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) {S : Set L} (hSA : S ⊆ A) {x : L}
    (hx : x ∈ (Submodule.span (Desingularization.LogRegularModels.localizationAt A p) S : Set L)) :
    ∃ b : A, b ∉ p ∧ ∃ y ∈ Ideal.span {s : A | (s : L) ∈ S}, (y : L) = (b : L) * x := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact ⟨1, h1, ⟨x, hSA hx⟩, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, h1, 0, Ideal.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, hb1, y1, hy1, e1⟩ := hx
    obtain ⟨b2, hb2, y2, hy2, e2⟩ := hy
    refine ⟨b1 * b2, fun h => (hp.mem_or_mem h).elim hb1 hb2, b2 * y1 + b1 * y2,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy1) (Ideal.mul_mem_left _ _ hy2), ?_⟩
    push_cast
    rw [e1, e2]; ring
  | smul r x _ hx =>
    obtain ⟨b, hb, y, hy, e⟩ := hx
    obtain ⟨a, c, hc, hrc⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hp).1 r.2
    have hc0 : (c : L) ≠ 0 := fun h0 => hc (by
      have : c = 0 := Subtype.ext h0
      rw [this]; exact p.zero_mem)
    refine ⟨c * b, fun h => (hp.mem_or_mem h).elim hc hb, a * y, Ideal.mul_mem_left _ _ hy, ?_⟩
    rw [Subalgebra.smul_def]
    push_cast
    rw [e, hrc]
    simp only [smul_eq_mul]
    field_simp

theorem mem_ideal_span_of_forall_maximal_mem_span_locAt {C : Subalgebra k L} {T : Set L} (hT : T ⊆ C) {b : L} (hb : b ∈ C)
    (hloc : ∀ Q : Ideal C, Q.IsMaximal → b ∈ (Submodule.span (Desingularization.LogRegularModels.localizationAt C Q) T : Set L)) :
    (⟨b, hb⟩ : C) ∈ Ideal.span {s : C | (s : L) ∈ T} := by
  by_contra hnot
  set I := Ideal.span {s : C | (s : L) ∈ T}
  have hJ : I.colon (Ideal.span {(⟨b, hb⟩ : C)}) ≠ ⊤ := by
    intro htop
    have h1 : (1 : C) ∈ I.colon (Ideal.span {(⟨b, hb⟩ : C)}) := by rw [htop]; exact Submodule.mem_top
    have := (Submodule.mem_colon.1 h1) _ (Ideal.mem_span_singleton_self _)
    rw [one_smul] at this
    exact hnot this
  obtain ⟨Q, hQ, hJQ⟩ := Ideal.exists_le_maximal _ hJ
  obtain ⟨c, hc, y, hy, e⟩ := exists_notMem_mul_mem_ideal_span_of_mem_span_locAt hQ.isPrime hT (hloc Q hQ)
  apply hc
  apply hJQ
  refine Submodule.mem_colon.2 (fun p hp => ?_)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hp
  have hcb : c * (⟨b, hb⟩ : C) = y := Subtype.ext (by rw [e]; rfl)
  have : c • (r * (⟨b, hb⟩ : C)) = r * y := by rw [smul_eq_mul, ← hcb]; ring
  rw [this]; exact I.mul_mem_left r hy

theorem mem_spanIn_of_mem_ideal_span {C : Subalgebra k L} {T : Set L} {y : C}
    (hy : y ∈ Ideal.span {s : C | (s : L) ∈ T}) : (y : L) ∈ spanIn C T := by
  induction hy using Submodule.span_induction with
  | mem s hs => exact Submodule.subset_span hs
  | zero => exact zero_mem (Submodule.span C T)
  | add x y _ _ h1 h2 => push_cast; exact add_mem h1 h2
  | smul a x _ hx =>
    have : ((a • x : C) : L) = a • (x : L) := rfl
    rw [this]; exact Submodule.smul_mem _ a hx

end GenL

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem coe_mem_spanIn_of_toE_le (K : IntermediateField k E) {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ spanIn R T)
    {C' : Subalgebra k E} (hRC : Statement.mapToExtension K R ≤ C') : (x : E) ∈ spanIn C' ((fun f : K => (f : E)) '' T) := by
  have hx' : x ∈ Submodule.span R T := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero =>
    show ((0 : K) : E) ∈ (Submodule.span C' ((fun f : K => (f : E)) '' T) : Set E)
    rw [ZeroMemClass.coe_zero]; exact Submodule.zero_mem _
  | add a b _ _ h1 h2 => push_cast; exact add_mem h1 h2
  | smul r y _ hy =>
    have hr : ((r : K) : E) ∈ C' := hRC ⟨r, r.2, rfl⟩
    have : (((r • y : K)) : E) = (⟨((r : K) : E), hr⟩ : C') • (y : E) := by
      show (((r : K) * y : K) : E) = ((r : K) : E) * (y : E)
      push_cast; rfl
    rw [this]; exact Submodule.smul_mem _ _ hy

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem spanIn_piGens_eq_spanIn_idealOnChart (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    (hL : IsFrameList ff V La) {A : Subalgebra k K} {h : Fin La.length → K} (hTA : IsTrivializedAffine V La A h)
    (C : Subalgebra k E) (hAC : Statement.mapToExtension K A ≤ C) :
    spanIn C (piGens K X π A) = spanIn C (Stages.idealOnChart K X π C) := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := h0.2.2.2.2.1

  have hpts : ∀ Q : Ideal C, Q.IsPrime → ∃ p : Ideal A, p.IsPrime ∧ Stages.LiesOverPoint K C Q (Desingularization.LogRegularModels.localizationAt A p) ∧
      ∃ R₁ ∈ X, Dominates (Desingularization.LogRegularModels.localizationAt A p) R₁ ∧ Stages.LiesOverPoint K C Q R₁ := by
    intro Q hQ
    obtain ⟨p, hp, hl⟩ := exists_liesOver_localizationAt_of_toE_le K hAC hQ
    obtain ⟨R₁, hR₁X, hd1⟩ := exists_dominated_of_isFrameOpen ff hL.1 _ (hTA.2.1 ⟨p, hp, rfl⟩)
    exact ⟨p, hp, hl, R₁, hR₁X, hd1, dominates_trans_of_dominates hl (dominates_toE_toE K hd1)⟩
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨f, hf, hall, rfl⟩
    refine ⟨hAC (coe_mem_toE_of_mem hf), fun Q hQ => ?_⟩
    obtain ⟨p, hp, hl, R₁, hR₁X, hd1, hl1⟩ := hpts Q hQ
    have hRAs : Desingularization.LogRegularModels.localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
    have hlocRA : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A p) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRAs).1
    have hfR : f ∈ spanIn (Desingularization.LogRegularModels.localizationAt A p) (π R₁) := by
      rw [← pull_eq_of_dominates hX subset_rfl π hlocRA hR₁X hd1]; exact hall _ hRAs
    have h2 := coe_mem_spanIn_of_toE_le K hfR hl.1
    have hst : π R₁ ⊆ {f | ∃ R ∈ X, Stages.LiesOverPoint K C Q R ∧ f ∈ π R} := fun g hg => ⟨R₁, hR₁X, hl1, hg⟩
    exact Submodule.span_mono (Set.image_mono (f := fun f : K => (f : E)) hst) h2
  · show (Submodule.span C (Stages.idealOnChart K X π C) : Set E) ⊆ (Submodule.span C (piGens K X π A) : Set E)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro b ⟨hbC, hball⟩
    obtain ⟨S, hSA, hSgen⟩ := piGens_coherent h0 ff hL.1 hTA.1 hTA.2.1
    have hTpi : (fun f : K => (f : E)) '' S ⊆ piGens K X π A := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hSA hs, fun R hR => by rw [hSgen R hR]; exact Submodule.subset_span hs, rfl⟩
    have hTC : (fun f : K => (f : E)) '' S ⊆ C := fun x hx => hAC (piGens_subset K X π A (hTpi hx))
    have hloc : ∀ Q : Ideal C, Q.IsMaximal →
        b ∈ (Submodule.span (Desingularization.LogRegularModels.localizationAt C Q) ((fun f : K => (f : E)) '' S) : Set E) := by
      intro Q hQ
      have hb := hball Q hQ.isPrime
      obtain ⟨p, hp, hl, R₁, hR₁X, hd1, hl1⟩ := hpts Q hQ.isPrime
      have hRAs : Desingularization.LogRegularModels.localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
      have hlocRA : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A p) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRAs).1
      have hsub : (fun f : K => (f : E)) '' {f | ∃ R ∈ X, Stages.LiesOverPoint K C Q R ∧ f ∈ π R} ⊆
          (Submodule.span (Desingularization.LogRegularModels.localizationAt C Q) ((fun f : K => (f : E)) '' S) : Set E) := by
        rintro _ ⟨f, ⟨R, hRX, hlR, hfR⟩, rfl⟩
        have he : R₁ = R := eq_of_liesOver_of_liesOver K X hX R₁ hR₁X R hRX C Q hQ.isPrime hl1 hlR
        have hf1 : f ∈ pullback X π (Desingularization.LogRegularModels.localizationAt A p) := Submodule.subset_span ⟨R₁, hR₁X, hd1, he ▸ hfR⟩
        rw [hSgen _ hRAs] at hf1
        exact coe_mem_spanIn_of_toE_le K hf1 hl.1
      exact (Submodule.span_le.2 hsub) hb
    have hmem := mem_ideal_span_of_forall_maximal_mem_span_locAt hTC hbC hloc
    exact Submodule.span_mono hTpi (mem_spanIn_of_mem_ideal_span hmem)

theorem goodAdmissibleCoverFn_frameKummerChart_of_isGood (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    (hL : IsFrameList ff V La) {A : Subalgebra k K} {h : Fin La.length → K} (hTA : IsTrivializedAffine V La A h)
    (hg : InvariantIdeals.IsFoliationGood K F (frameKummerChart ff A La h) (piGens K X π A)) :
    goodAdmissibleCoverFn K F X π (frameKummerChart ff A La h) :=
  isGood_congr_spanIn K F (spanIn_piGens_eq_spanIn_idealOnChart K F X π h0 ff hL hTA _
    (KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A))) hg

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isCoveredPair_of_isKummerChartSystem_of_openInModel (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS)
    (hMV : ∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace V W) (hMY : ∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (normalizedBlowup V af) W)
    (hCov : ∀ R ∈ normalizedBlowup V af, ∃ c, ∃ Q : Ideal (CS.chart c), Q.IsPrime ∧ Stages.LiesOverPoint K (CS.chart c) Q R)
    (hRest : KummerCoveredPairSeparatednessClauses K (normalizedBlowup V af) CS) :
    Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS := by
  refine isCoveredPair_of_isKummerChartSystem_of_good K F X π h0 hKD ff hD hK hMV hMY ?_ hCov hRest
  intro c
  obtain ⟨A, h, A', m, hTA, hg, -, -, -, -, -, hAc, -⟩ := hK c
  rw [hAc]
  exact goodAdmissibleCoverFn_frameKummerChart_of_isGood K F X π h0 ff hD.1.1 hTA hg

end Foliation.AllRanks.Global.FieldCriterion
