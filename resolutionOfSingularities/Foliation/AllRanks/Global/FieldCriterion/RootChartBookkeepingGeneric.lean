import Foliation.AllRanks.Global.FieldCriterion.RootChartBookkeepingReduction
import Foliation.AllRanks.Global.Stages.SystemChartLocalization
import Foliation.AllRanks.Global.FieldCriterion.ConjugateChartsUnderAutomorphism

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fracE_rootChart_le (B : Subalgebra k E) (J : Set E) (ph s : E) :
    InvariantIdeals.fractionFieldIn (Stages.rootChart B J ph s) ≤ IntermediateField.adjoin k ((B : Set E) ∪ {s}) := by
  unfold InvariantIdeals.fractionFieldIn
  rw [IntermediateField.adjoin_le_iff]
  intro x hx; exact hx.2

theorem mem_idealSet_iff {D : Subalgebra k E} (Q : Ideal D) (x : D) : (x : E) ∈ Stages.idealSet Q ↔ x ∈ Q := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rw [← this]; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem liesOver_of_autImage (K : IntermediateField k E) {C B'' : Subalgebra k E} (σ : E ≃ₐ[K] E)
    (hmem : ∀ c : C, σ (c : E) ∈ B'') {Q'' : Ideal B''} (hQ'' : Q''.IsPrime) {P : Ideal C} (hP : P.IsPrime)
    (hPQ : ∀ c : C, ((⟨σ c, hmem c⟩ : B'') ∈ Q'' ↔ c ∈ P)) {R : Subalgebra k K}
    (hl : Stages.LiesOverPoint K C P R) : Stages.LiesOverPoint K B'' Q'' R := by
  have hnQ : ∀ b : C, b ∉ P → (⟨σ b, hmem b⟩ : B'') ∉ Q'' := fun b hb hm => hb ((hPQ b).1 hm)
  have hfix : ∀ r : K, σ ((r : K) : E) = ((r : K) : E) := fun r => σ.commutes r
  refine ⟨?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    have hr' : ((r : K) : E) ∈ Desingularization.LogRegularModels.localizationAt C P := hl.1 ⟨r, hr, rfl⟩
    obtain ⟨a, b, hb, hab⟩ := (InvariantIdeals.mem_localizationAt_iff_div hP).1 hr'
    have e : ((r : K) : E) = σ a / σ b := by
      rw [← map_div₀, ← hab, hfix r]
    show ((r : K) : E) ∈ Desingularization.LogRegularModels.localizationAt B'' Q''
    rw [e, div_eq_mul_inv]
    exact (Desingularization.LogRegularModels.localizationAt B'' Q'').mul_mem (InvariantIdeals.self_le_localizationAt B'' Q'' (hmem a))
      (InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨σ b, hmem b⟩ : B'') (hnQ b hb))
  · intro x hx
    obtain ⟨r, -, rfl⟩ := hx.1
    have hx' := hl.2 hx
    obtain ⟨a, b, ha, hb, hab⟩ := exists_quotient_of_mem_nonUnits_localizationAt hP hx'
    show ((r : K) : E) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B'' Q'')
    have e : ((r : K) : E) = σ a / σ b := by
      rw [← map_div₀, ← hab]; exact (hfix r).symm
    rw [e]
    exact quotient_mem_nonUnits_localizationAt hQ'' (a := ⟨σ a, hmem a⟩) (b := ⟨σ b, hmem b⟩) ((hPQ a).2 ha) (hnQ b hb)

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def EtaleChartPrimeLiesOverPoint' : Prop :=
  ∀ (Y : Model k K) (CS : Stages.ChartFamily k E), Stages.CoversCoarse K Y CS →
  ∀ B : Subalgebra k E, Stages.IsEtaleChart K CS B → ∀ P : Ideal B, P.IsPrime → ∃ R ∈ Y, Stages.LiesOverPoint K B P R

def EtaleChartLocalIsNormalizationLocal' : Prop :=
  IsNormalVariety X → ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ (CS : Stages.ChartFamily k E), Stages.ChartsQuasiFiniteSeparated K Y CS → (∀ c, ∀ a : K, (a : E) ∈ Stages.fracE (CS.chart c)) →
  ∀ B : Subalgebra k E, Stages.IsEtaleChart K CS B → ∀ P : Ideal B, P.IsPrime → ∀ R ∈ Y, Stages.LiesOverPoint K B P R →
    ∃ M : Ideal (Stages.integralClosureIn K R (IntermediateField.adjoin k (B : Set E))), M.IsMaximal ∧
      Stages.locE B P = Stages.locE (Stages.integralClosureIn K R (IntermediateField.adjoin k (B : Set E))) M

def PointBelowClosedPointIsClosed' : Prop :=
  IsNormalVariety X → ∀ (Y : Model k K) (c : IdealSheaf k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) → IsCoherentIdeal Y c →
  ∀ y' y : Subalgebra k K, IsClosedPointIn (normalizedBlowup Y c) y' → y ∈ Y → Dominates y' y → IsClosedPointIn Y y

def NormalizationLocalAfterConjugateEtale' : Prop :=
  IsNormalVariety X → ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) → ∀ y' ∈ Y,
  ∀ (C : Subalgebra k E) (P : Ideal C), Stages.IsNormalDomE C → P.IsPrime → Stages.LiesOverPoint K C P y' →
    (∃ M : Ideal (Stages.integralClosureIn K y' (IntermediateField.adjoin k (C : Set E))), M.IsMaximal ∧
      Stages.locE C P = Stages.locE (Stages.integralClosureIn K y' (IntermediateField.adjoin k (C : Set E))) M) →
  ∀ (σ : E ≃ₐ[K] E) (B'' : Subalgebra k E) (Q'' : Ideal B''), Stages.autImage K σ C ≤ B'' → Stages.IsNormalDomE B'' →
    Q''.IsPrime → (∀ c : C, (σ (c : E) ∈ Stages.idealSet Q'' ↔ c ∈ P)) →
    Stages.IsEtaleOverAt (Stages.autImage K σ C) B'' (Stages.idealSet Q'') →
  ∃ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), B'' ≤ B₁ ∧ Stages.IsNormalDomE B₁ ∧ Q₁.IsPrime ∧
    Stages.idealSet Q₁ ∩ (B'' : Set E) = Stages.idealSet Q'' ∧ Stages.IsEtaleOverAt B'' B₁ (Stages.idealSet Q₁) ∧
    (∃ M : Ideal (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))), M.IsMaximal ∧
      Stages.locE B₁ Q₁ = Stages.locE (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))) M) ∧
    ∃ (A₀ : Subalgebra k K) (C₀ : Subalgebra k E), IsAffineChart A₀ ∧ spec A₀ ⊆ Y ∧ y' ∈ spec A₀ ∧
      Statement.mapToExtension K A₀ ≤ C₀ ∧ (∀ c ∈ C₀, IsIntegral (Statement.mapToExtension K A₀) c) ∧ C₀ ≤ B₁ ∧ Stages.IsEtaleOverAt C₀ B₁ (Stages.idealSet Q₁) ∧
      InvariantIdeals.fractionFieldIn C₀ ≤ InvariantIdeals.fractionFieldIn (Stages.autImage K σ C)

def EtChartConjugateIsEtChart : Prop :=
  ∀ (CS : Stages.ChartFamily k E) (B : Subalgebra k E) (σ : E ≃ₐ[K] E), Stages.IsEtaleChart K CS B →
    Stages.IsEtaleChart K CS (Stages.autImage K σ B)

theorem fracE_resolutionSequence_charts {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K} {V Yq : Model k K}
    {CS : Stages.ChartSystem k E K} (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS) {S : Stages.ResolutionSequence k E K}
    (hR : IsResolutionOutput K F X π Yq CS S) : ∀ i ≤ S.length, ∀ c, ∀ a : K, (a : E) ∈ Stages.fracE ((S.charts i).chart c) := by
  intro i hi
  cases i with
  | zero =>
    rw [hR.2.1]
    intro c a
    have hch := hCP.2.2.2.2.2.2.2.2.1 c
    obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hch.1.2.1 a
    have hle : Statement.mapToExtension K (CS.base c) ≤ CS.chart c := hch.2.2.1.1.trans hch.2.2.2.2.2.1
    refine ⟨((x : K) : E), hle ⟨x, hx, rfl⟩, ((y : K) : E), hle ⟨y, hy, rfl⟩, (map_ne_zero K.val).2 hy0, ?_⟩
    exact map_div₀ K.val x y
  | succ j =>
    intro c a
    obtain ⟨B, hB, -, ph, -, -, s, -, hc⟩ := (hR.2.2.1 j (by omega)).2.1 c
    rw [hc]
    obtain ⟨x, hx, y, hy, hy0, e⟩ := hB.2.1 a
    exact ⟨x, Stages.base_le_rootChart _ _ _ _ hx, y, Stages.base_le_rootChart _ _ _ _ hy, hy0, e⟩

theorem rootChartOverPreviousStage'_of_generic (hPt : EtaleChartPrimeLiesOverPoint' K) (hZ : SystemChartLocalIsNormalizationLocal K X π) (hCl : PointBelowClosedPointIsClosed' K X π) (hZB : NormalizationLocalAfterConjugateEtale' K X π)
    (hSm : EtChartConjugateIsEtChart K) : RootChartOverPreviousStage' K F X π := by
  intro hS ff V Yq Laq CS hL hCP hKC S hR i hi y' hy' B hB Q hQ hlo
  have h0 : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hRp := hR.2.2.2.2.1
  have hRS := hR.2.2.1 i hi
  have hzs := hR.2.2.2.2.2.2.2.2
  obtain ⟨c', σ, B'', Q'', hQ'', hBB'', hσB'', hB''n, htr'', hEtB, hEtC⟩ := hB.2.2 Q hQ
  obtain ⟨Bi₀, hBi₀, hSy₀, ph, hph, hph0, s, hs, hc'eq⟩ := hRS.2.1 c'
  have he : 0 < S.rootOrder i := hRS.1
  have hIdl := (hRp.2 i hi).1
  have hJsub : S.center i Bi₀ ⊆ Bi₀ := by
    obtain ⟨⟨I, hI⟩, -⟩ := hIdl.1 Bi₀ hBi₀ hSy₀
    rw [hI]; rintro _ ⟨x, -, rfl⟩; exact x.2
  have hphB : ph ∈ Bi₀ := hJsub hph

  have hsm : Stages.autImage K σ ((S.charts (i + 1)).chart c') =
      Stages.rootChart (Stages.autImage K σ Bi₀) (σ '' S.center i Bi₀) (σ ph) (σ s) := by
    rw [hc'eq]; exact Stages.autImage_rootChart K σ Bi₀ (S.center i Bi₀) ph s (S.rootOrder i) he hs hJsub hphB
  have hBi := hSm (S.charts i) Bi₀ σ hBi₀
  have hjσ : S.center i (Stages.autImage K σ Bi₀) = σ '' S.center i Bi₀ := hIdl.2.2 σ Bi₀ hBi₀ hSy₀
  have hJσ : σ '' S.center i Bi₀ ⊆ Stages.autImage K σ Bi₀ := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hJsub hx, rfl⟩
  have hphσ : σ ph ∈ Stages.autImage K σ Bi₀ := ⟨ph, hphB, rfl⟩
  have hsσ : (σ s) ^ S.rootOrder i = σ ph := by rw [← map_pow, hs]
  have hRC : Stages.rootChart (Stages.autImage K σ Bi₀) (σ '' S.center i Bi₀) (σ ph) (σ s) ≤ B'' := hsm ▸ hσB''
  have hBiB'' : Stages.autImage K σ Bi₀ ≤ B'' := (Stages.base_le_rootChart _ _ _ _).trans hRC
  have hsB'' : σ s ∈ B'' := hRC (Stages.root_mem_rootChart _ _ _ _ (S.rootOrder i) he hsσ hphσ)
  have hdivB'' : ∀ f ∈ S.center i (Stages.autImage K σ Bi₀), f / σ ph ∈ B'' := by
    intro f hf; rw [hjσ] at hf
    exact hRC (Stages.div_mem_rootChart _ _ _ _ hJσ hphσ hf)

  have hmem : ∀ c : (S.charts (i + 1)).chart c', σ (c : E) ∈ B'' := fun c => hσB'' ⟨c, c.2, rfl⟩
  let ψ : (S.charts (i + 1)).chart c' →ₐ[k] B'' :=
    ((σ.toAlgHom.restrictScalars k).comp ((S.charts (i + 1)).chart c').val).codRestrict B'' hmem
  let P : Ideal ((S.charts (i + 1)).chart c') := Q''.comap ψ
  have hP : P.IsPrime := Ideal.IsPrime.comap ψ
  have hPQ : ∀ c : (S.charts (i + 1)).chart c', ((⟨σ c, hmem c⟩ : B'') ∈ Q'' ↔ c ∈ P) := fun c => Iff.rfl
  have hlo'' : Stages.LiesOverPoint K B'' Q'' y' := liesOver_of_le_of_inter_eq K hBB'' hQ'' htr'' hlo
  obtain ⟨W1, hW1m, hW1o⟩ := (hRp.1 (i + 1) (by omega)).1
  have hW1v : IsNormalVariety W1 := isNormalVariety_of_isNormalizedBlowupModel' hCP.2.1 hW1m
  obtain ⟨R, hR₁, hloR⟩ := (hRp.1 (i + 1) (by omega)).2.2.1.1 c' P hP
  have hRy' : R = y' := pointsUnderPrimeEqual K W1 hW1v R (hW1o.1 hR₁) y' (hW1o.1 hy'.1) B'' Q'' hQ''
    (liesOver_of_autImage K σ hmem hQ'' hP hPQ hloR) hlo''
  rw [hRy'] at hloR
  have hzC := (hzs (i + 1) (by omega)).1 c' P hP y' hy'.1 hloR
  have hPQ' : ∀ c : (S.charts (i + 1)).chart c', (σ (c : E) ∈ Stages.idealSet Q'' ↔ c ∈ P) := fun c =>
    (mem_idealSet_iff Q'' ⟨σ c, hmem c⟩).trans (hPQ c)
  obtain ⟨B₁, Q₁, hB''B₁, hB₁n, hQ₁, htr₁, hEt₁, hzB₁, A₀, C₀, hA₀, hA₀Y, hy'A₀, hAC, hCint, hCB₁, hEtC₀, hfrC₀⟩ :=
    hZB hCP.2.1 (S.coarseSpace (i + 1)) (hRp.1 (i + 1) (by omega)).1 y' hy'.1 ((S.charts (i + 1)).chart c') P
      ((hRp.1 (i + 1) (by omega)).2.1 c') hP hloR hzC σ B'' Q'' hσB'' hB''n hQ'' hPQ' hEtC

  let P' : Ideal (Stages.autImage K σ Bi₀) := Q''.comap (Subalgebra.inclusion hBiB'')
  have hP' : P'.IsPrime := Ideal.IsPrime.comap _
  have hpsetP' : Stages.idealSet P' = Stages.idealSet Q'' ∩ (Stages.autImage K σ Bi₀ : Set E) :=
    Stages.idealSet_comap_inclusion_eq_inter hBiB'' Q''
  obtain ⟨y, hyY, hloy⟩ := hPt (S.coarseSpace i) (S.charts i) (hRp.1 i (by omega)).2.2.1 _ hBi P' hP'
  have hnbl : S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) := (hRp.2 i hi).2.2.1
  obtain ⟨y₀, hy₀, hd₀⟩ := exists_dominated_of_mem_nbl' (hnbl ▸ hy'.1)
  have hlo₀ : Stages.LiesOverPoint K B'' Q'' y₀ :=
    ⟨le_trans (dominates_toE' K hd₀).1 hlo''.1, (dominates_toE' K hd₀).2.trans hlo''.2⟩
  have hloy'' : Stages.LiesOverPoint K B'' Q'' y := liesOver_of_le_of_inter_eq K hBiB'' hQ'' hpsetP'.symm hloy
  obtain ⟨Wi, hWim, hWio⟩ := (hRp.1 i (by omega)).1
  have hWiv : IsNormalVariety Wi := isNormalVariety_of_isNormalizedBlowupModel' hCP.2.1 hWim
  have hyy₀ : y = y₀ := pointsUnderPrimeEqual K Wi hWiv y (hWio.1 hyY) y₀ (hWio.1 hy₀) B'' Q'' hQ'' hloy'' hlo₀
  have hdom : Dominates y' y := hyy₀ ▸ hd₀
  have hycl : IsClosedPointIn (S.coarseSpace i) y :=
    hCl hCP.2.1 (S.coarseSpace i) (S.coarseIdeal i) (hRp.1 i (by omega)).1 (hRp.2 i hi).2.1 y' y (hnbl ▸ hy') hyY hdom
  have hzBi := hZ hCP.2.1 (S.coarseSpace i) (hRp.1 i (by omega)).1 (S.charts i) (hzs i (by omega))
    (fracE_resolutionSequence_charts K hCP hR i (by omega)) _ hBi (Stages.IsSystemChart.autImage K hSy₀ σ) P' hP' y hyY hloy

  have hsub'' : (B : Set E) ⊆ (B'' : Set E) := hBB''
  have hsubi : (Stages.autImage K σ Bi₀ : Set E) ⊆ (B'' : Set E) := hBiB''
  refine ⟨B₁, Q₁, hQ₁, hBB''.trans hB''B₁, hB₁n, ?_, isEtaleOverAt_trans hQ₁ htr₁ hEtB hEt₁,
    Stages.autImage K σ Bi₀, P', y, σ ph, σ s, hBi, Stages.IsSystemChart.autImage K hSy₀ σ, hP', hBiB''.trans hB''B₁, ?_, hycl, hloy, hzBi, hzB₁,
    hjσ ▸ ⟨ph, hph, rfl⟩, (map_ne_zero σ).2 hph0, hsσ, hB''B₁ hsB'', fun f hf => hB''B₁ (hdivB'' f hf),
    A₀, C₀, hA₀, hA₀Y, hy'A₀, hAC, hCint, hCB₁, hEtC₀, ?_⟩
  · rw [← htr'', ← htr₁, Set.inter_assoc, Set.inter_eq_right.2 hsub'']
  · rw [hpsetP', ← htr₁, Set.inter_assoc, Set.inter_eq_right.2 hsubi]
  · refine hfrC₀.trans ?_
    rw [hsm]; exact fracE_rootChart_le _ _ _ _

theorem chartFieldKummerForm_of_generic_inputs (hLF : LocalFieldComparisonAtClosedPoint K X π) (hAdj : UnitRootInCompatibleNbhd K X π) (h3 : CompatibleNbhdTransport K X π)
    (h4 : NewRootInCompatibleField K F X π) (hPt : EtaleChartPrimeLiesOverPoint' K) (hZ : SystemChartLocalIsNormalizationLocal K X π) (hCl : PointBelowClosedPointIsClosed' K X π)
    (hZB : NormalizationLocalAfterConjugateEtale' K X π) (hSm : EtChartConjugateIsEtChart K) : ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_rootOfUnit_bookkeepingCore K F X π hLF hAdj (rootChartOverPreviousStage'_of_generic K F X π hPt hZ hCl hZB hSm) h3 h4

end Foliation.AllRanks.Global.FieldCriterion
