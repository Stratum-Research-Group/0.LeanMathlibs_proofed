import Foliation.AllRanks.Global.FieldCriterion.DominatingValuationRing

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

section GenJ8

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def valuationSubringInclusion (W : ValuationSubring E) (B : Subalgebra k E) (hBW : ∀ x ∈ B, x ∈ W) : B →+* W where
  toFun := fun b => ⟨b, hBW b b.2⟩
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

def valuationCentre (W : ValuationSubring E) (B : Subalgebra k E) (hBW : ∀ x ∈ B, x ∈ W) : Ideal B :=
  Ideal.comap (valuationSubringInclusion W B hBW) (IsLocalRing.maximalIdeal W)

def valuationMaximalIdealSet (W : ValuationSubring E) : Set E := {x | ∃ h : x ∈ W, (⟨x, h⟩ : W) ∈ IsLocalRing.maximalIdeal W}

theorem spanIn_subset_valuationMaximalIdealSet (W : ValuationSubring E) {R : Subalgebra k E} (hRW : ∀ x ∈ R, x ∈ W) {T : Set E}
    (hT : T ⊆ valuationMaximalIdealSet W) : spanIn R T ⊆ valuationMaximalIdealSet W := by
  intro x hx
  show x ∈ valuationMaximalIdealSet W
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact ⟨zero_mem W, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨add_mem hx1 hy1, Ideal.add_mem _ hx2 hy2⟩
  | smul r x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    have hr := hRW _ r.2
    refine ⟨by rw [Subalgebra.smul_def]; exact mul_mem hr hx1, ?_⟩
    have : (⟨(r • x : E), by rw [Subalgebra.smul_def]; exact mul_mem hr hx1⟩ : W) = ⟨_, hr⟩ * ⟨x, hx1⟩ :=
      Subtype.ext (show r • x = (r : E) * x from (Subalgebra.smul_def r x).trans (smul_eq_mul _ _))
    rw [this]; exact Ideal.mul_mem_left _ _ hx2

theorem locE_valuationCentre_subset_valuationSubring (W : ValuationSubring E) {B : Subalgebra k E} (hBW : ∀ x ∈ B, x ∈ W) :
    ∀ x ∈ Stages.locE B (valuationCentre W B hBW), x ∈ W := by
  intro x hx
  have hP : (valuationCentre W B hBW).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨a, s, hs, rfl⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hP).1 hx
  have hsu : IsUnit (⟨s, hBW s s.2⟩ : W) := by
    by_contra h
    exact hs ((IsLocalRing.mem_maximalIdeal _).2 h)
  obtain ⟨w, hw⟩ := hsu
  have hs0 : (s : E) ≠ 0 := by
    intro h0
    have : (⟨s, hBW s s.2⟩ : W) = 0 := Subtype.ext h0
    rw [this] at hw; exact w.ne_zero hw
  have e := congrArg (fun y : W => (y : E)) w.mul_inv
  simp only [hw, MulMemClass.coe_mul, OneMemClass.coe_one] at e
  have e2 : (((w⁻¹ : Wˣ) : W) : E) = (s : E)⁻¹ := eq_inv_of_mul_eq_one_right e
  rw [div_eq_mul_inv, ← e2]
  exact mul_mem (hBW a a.2) ((w⁻¹ : Wˣ) : W).2

theorem maximalIdeal_locE_valuationCentre_subset (W : ValuationSubring E) {B : Subalgebra k E} (hBW : ∀ x ∈ B, x ∈ W)
    [IsLocalRing (Stages.locE B (valuationCentre W B hBW))] (y : Stages.locE B (valuationCentre W B hBW))
    (hy : y ∈ IsLocalRing.maximalIdeal (Stages.locE B (valuationCentre W B hBW))) : (y : E) ∈ valuationMaximalIdealSet W := by
  have hP : (valuationCentre W B hBW).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨a, s, hs, hys⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hP).1 y.2
  have hs0 : (s : E) ≠ 0 := fun h0 => hs (by
    have : s = 0 := Subtype.ext h0
    rw [this]; exact Ideal.zero_mem _)
  have haP : a ∈ valuationCentre W B hBW := by
    by_contra haP
    apply (IsLocalRing.mem_maximalIdeal _).1 hy
    have ha0 : (a : E) ≠ 0 := fun h0 => haP (by
      have : a = 0 := Subtype.ext h0
      rw [this]; exact Ideal.zero_mem _)
    have hinvO : (s : E) / a ∈ Stages.locE B (valuationCentre W B hBW) :=
      (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hP).2 ⟨s, a, haP, rfl⟩
    refine ⟨⟨y, ⟨_, hinvO⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · show (y : E) * ((s : E) / a) = 1
      rw [hys]; field_simp
    · show ((s : E) / a) * (y : E) = 1
      rw [hys]; field_simp
  have hyW := locE_valuationCentre_subset_valuationSubring W hBW _ y.2
  refine ⟨hyW, ?_⟩
  have hsu : IsUnit (⟨s, hBW s s.2⟩ : W) := by
    by_contra h
    exact hs ((IsLocalRing.mem_maximalIdeal _).2 h)
  obtain ⟨w, hw⟩ := hsu
  have e := congrArg (fun y : W => (y : E)) w.mul_inv
  simp only [hw, MulMemClass.coe_mul, OneMemClass.coe_one] at e
  have e2 : (((w⁻¹ : Wˣ) : W) : E) = (s : E)⁻¹ := eq_inv_of_mul_eq_one_right e
  have : (⟨(y : E), hyW⟩ : W) = ⟨a, hBW a a.2⟩ * ((w⁻¹ : Wˣ) : W) :=
    Subtype.ext (show (y : E) = (a : E) * (((w⁻¹ : Wˣ) : W) : E) by rw [e2, hys, div_eq_mul_inv])
  rw [this]
  exact Ideal.mul_mem_right _ _ haP

theorem dvr_dvd_or_eq_mul_maximalIdeal {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (a b : O) (hb : b ≠ 0) :
    (∃ c : O, a = b * c) ∨ (a ≠ 0 ∧ ∃ c ∈ IsLocalRing.maximalIdeal O, b = a * c) := by
  by_cases ha : a = 0
  · exact Or.inl ⟨0, by rw [ha, mul_zero]⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hϖ
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
  rcases le_or_gt n m with hnm | hmn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    refine Or.inl ⟨↑(v⁻¹ * u) * ϖ ^ d, ?_⟩
    rw [hu, hv, pow_add]
    have : (↑(v⁻¹ * u) : O) = ↑v⁻¹ * ↑u := by push_cast; ring
    rw [this]
    calc (↑u * (ϖ ^ n * ϖ ^ d) : O) = (↑v * ↑v⁻¹) * ↑u * ϖ ^ n * ϖ ^ d := by rw [Units.mul_inv, one_mul]; ring
      _ = ↑v * ϖ ^ n * (↑v⁻¹ * ↑u * ϖ ^ d) := by ring
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hmn
    refine Or.inr ⟨ha, ↑(u⁻¹ * v) * ϖ ^ (d + 1), Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hϖm _ d.succ_pos), ?_⟩
    rw [hu, hv, hd]
    have : (↑(u⁻¹ * v) : O) = ↑u⁻¹ * ↑v := by push_cast; ring
    rw [this]
    calc (↑v * ϖ ^ (m + d + 1) : O) = (↑u * ↑u⁻¹) * ↑v * ϖ ^ m * ϖ ^ (d + 1) := by
          rw [Units.mul_inv, one_mul]; ring
      _ = ↑u * ϖ ^ m * (↑u⁻¹ * ↑v * ϖ ^ (d + 1)) := by ring

end GenJ8

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def ValuativeProperOnEtaleCharts : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb →
    ∀ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS →
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π (normalizedBlowup V af) CS S →
    ∀ (W : ValuationSubring E) (B0 : Subalgebra k E), Stages.IsEtaleChart K (S.charts 0) B0 → (∀ x ∈ B0, x ∈ W) →
      ∃ B : Subalgebra k E, Stages.IsEtaleChart K (S.charts S.length) B ∧ B0 ≤ B ∧ ∀ x ∈ B, x ∈ W

def CentreIsDivisorOverZ : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb →
    ∀ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS →
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π (normalizedBlowup V af) CS S →
    ∀ i : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup V af) i → IsCosupportedIn (normalizedBlowup V af) i (pullback ff.model ff.β) → S.coarseSpace S.length = normalizedBlowup (normalizedBlowup V af) i →
    ∀ U : Model k K, IsOpenSubspace U (normalizedBlowup V af) → IsListedPiece ff U (listOnBlowup V La Mb) →
    ∀ (A : Subalgebra k K) (h : Fin (listOnBlowup V La Mb).length → K), IsTrivializedAffine U (listOnBlowup V La Mb) A h →
      Stages.IsEtaleChart K CS.toChartFamily (frameKummerChart ff A (listOnBlowup V La Mb) h) →
      InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K A) (frameKummerChart ff A (listOnBlowup V La Mb) h) (piGens K X π A) →
    ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) (WithTop ℤ),
      InvariantIdeals.IsReesValuation (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) μ →
    ∀ W : ValuationSubring E, (∀ x ∈ InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) μ, x ∈ W) →
      (∀ x (hx : x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)), x ∈ W → 0 ≤ μ ⟨x, hx⟩) →
    ∀ B : Subalgebra k E, Stages.IsEtaleChart K (S.charts S.length) B → frameKummerChart ff A (listOnBlowup V La Mb) h ≤ B →
    ∀ hBW : (∀ x ∈ B, x ∈ W),
      IsDiscreteValuationRing (Stages.locE B (valuationCentre W B hBW)) ∧ (∃ b ∈ Stages.idealOnChart K X π B, b ≠ 0) ∧
        Stages.idealOnChart K X π B ⊆ Stages.idealSet (valuationCentre W B hBW)

theorem reesValuationsChartForm_of_valuativeProper_of_centreIsDivisor (hCh : ValuativeProperOnEtaleCharts K F X π) (hC : CentreIsDivisorOverZ K F X π) : ReesValuationsChartForm K F X π := by
  intro hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh hEt hgc μ hμ
  obtain ⟨W, hW1, hW2, -⟩ := exists_valuationSubring_dominating_valuationRingIn (InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) μ
  have hle0 : Statement.mapToExtension K A ≤ frameKummerChart ff A (listOnBlowup V La Mb) h :=
    fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A) hx
  have hcA : InvariantIdeals.sectionsOnPiece K i A ⊆ frameKummerChart ff A (listOnBlowup V La Mb) h := by
    rintro x ⟨f, hf, -, rfl⟩
    exact hle0 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  have hAW : ∀ x ∈ frameKummerChart ff A (listOnBlowup V La Mb) h, x ∈ W := fun x hx =>
    hW1 x ⟨InvariantIdeals.mem_fractionFieldIn_of_mem _ hx,
      InvariantIdeals.isReesValuation_nonneg _ (InvariantIdeals.sectionsOnPiece K i A) hcA μ hμ ⟨x, InvariantIdeals.mem_fractionFieldIn_of_mem _ hx⟩ hx⟩
  have hEt0 : Stages.IsEtaleChart K (S.charts 0) (frameKummerChart ff A (listOnBlowup V La Mb) h) := by rw [hSo.2.1]; exact hEt
  obtain ⟨Bl, hBl, hle, hBlW⟩ := hCh hS ff V La af Mb hD CS hK hCP S hSo W _ hEt0 hAW
  obtain ⟨hDVR, hne, hsub⟩ :=
    hC hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh hEt hgc μ hμ W hW1 hW2 Bl hBl hle hBlW
  haveI := hDVR
  have hP : (valuationCentre W Bl hBlW).IsPrime := Ideal.IsPrime.comap _
  have hBO : ∀ x ∈ Bl, x ∈ Stages.locE Bl (valuationCentre W Bl hBlW) :=
    fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  refine ⟨Bl, hBl, hle, valuationCentre W Bl hBlW, hP, hDVR, ?_, hne, hsub⟩
  intro x hx
  constructor
  · intro h0
    have hxW : x ∈ W := hW1 x ⟨hx, h0⟩
    obtain ⟨a, ha, b, hb, hb0, hxab⟩ := InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn x hx
    have haO := hBO a (hle ha)
    have hbO := hBO b (hle hb)
    have hbne : (⟨b, hbO⟩ : Stages.locE Bl (valuationCentre W Bl hBlW)) ≠ 0 := fun h0' => hb0 (congrArg Subtype.val h0')
    rcases dvr_dvd_or_eq_mul_maximalIdeal (⟨a, haO⟩ : Stages.locE Bl (valuationCentre W Bl hBlW)) ⟨b, hbO⟩ hbne with ⟨c, hc⟩ | ⟨ha0, c, hcm, hc⟩
    · have e := congrArg Subtype.val hc
      simp only [Subalgebra.coe_mul] at e
      have : x = (c : E) := by rw [hxab, e]; field_simp
      rw [this]; exact c.2
    · exfalso
      have ha0' : a ≠ 0 := fun h0' => ha0 (Subtype.ext h0')
      obtain ⟨hcW1, hcW2⟩ := maximalIdeal_locE_valuationCentre_subset W hBlW c hcm
      have e := congrArg Subtype.val hc
      simp only [Subalgebra.coe_mul] at e
      have hc0 : (c : E) ≠ 0 := by intro h0'; apply hb0; rw [e, h0', mul_zero]
      have hxc : x * (c : E) = 1 := by rw [hxab, e]; field_simp [ha0', hc0]
      have e2 : (⟨x, hxW⟩ : W) * ⟨c, hcW1⟩ = 1 := Subtype.ext hxc
      apply (IsLocalRing.maximalIdeal.isMaximal W).ne_top
      rw [Ideal.eq_top_iff_one, ← e2]
      exact Ideal.mul_mem_left _ _ hcW2
  · intro hxO
    exact hW2 x hx (locE_valuationCentre_subset_valuationSubring W hBlW x hxO)

theorem derivationsPreserveReesValuations_of_valuativeProper_of_centreIsDivisor (hCh : ValuativeProperOnEtaleCharts K F X π) (hC : CentreIsDivisorOverZ K F X π) : DerivationsPreserveReesValuations K F X π :=
  derivationsPreserveReesValuations_of_reesValuationsChartForm K F X π (reesValuationsChartForm_of_valuativeProper_of_centreIsDivisor K F X π hCh hC) (kummerTsharpLeTB K F X π)

theorem resolutionForListsInvariance_of_centreIsDivisorOverZ (hb : ListedPieceLocallyGoodCover K F X π) (hEt : KummerChartIsEtaleChart K F X π) (hCh : ValuativeProperOnEtaleCharts K F X π)
    (hC : CentreIsDivisorOverZ K F X π) (hNC : NormalizedBlowupCompositionTrivial K F X π)
    (hNEall : FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
      (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb → ∀ CS : Stages.ChartSystem k E K,
      IsKummerChartSystem K F X π ff V La af Mb CS → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
      NonEtaleLocusOver K F X π ff V af Mb CS) :
    ResolutionForListsInvariance K F X π :=
  resolutionForListsInvariance_of_derivationsPreserveReesValuations K F X π hb hEt (derivationsPreserveReesValuations_of_valuativeProper_of_centreIsDivisor K F X π hCh hC) hNC hNEall

end Foliation.AllRanks.Global.FieldCriterion
