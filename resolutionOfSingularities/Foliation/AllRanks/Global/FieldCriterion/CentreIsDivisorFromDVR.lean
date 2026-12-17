import Foliation.AllRanks.Global.FieldCriterion.ValuationCentreOnCharts
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverLemmas

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isReesValuation_pos_on_generators (C : Subalgebra k E) (I : Set E) (hI : I ⊆ C) (μ : AddValuation (InvariantIdeals.fractionFieldIn C) (WithTop ℤ))
    (hμ : InvariantIdeals.IsReesValuation C I μ) : ∀ x (hx : x ∈ I), 0 < μ ⟨x, InvariantIdeals.mem_fractionFieldIn_of_mem C (hI hx)⟩ := by
  obtain ⟨-, a, ha, ha0, Q, hQ, -, haQ, hO⟩ := hμ
  have hsubN : C ≤ InvariantIdeals.normalizedBlowupChart C I a := InvariantIdeals.le_normalizedBlowupChart C I hI a ha
  have haN : a ∈ InvariantIdeals.normalizedBlowupChart C I a := by
    have : ∀ y ∈ spanIn C I, y ∈ InvariantIdeals.normalizedBlowupChart C I a := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hsubN (hI hy)
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul r x _ hx => rw [Subalgebra.smul_def]; exact mul_mem (hsubN r.2) hx
    exact this a ha
  have hloc : ∀ y ∈ InvariantIdeals.normalizedBlowupChart C I a, y ∈ (Statement.RationalCharts.localizationAt (InvariantIdeals.normalizedBlowupChart C I a) Q : Set E) := by
    intro y hy
    rw [InvariantIdeals.localizationAt_ideal_eq_localizationAt hQ]; exact InvariantIdeals.self_le_localizationAt _ Q hy
  have hfa : ∀ y ∈ InvariantIdeals.normalizedBlowupChart C I a, y ∈ InvariantIdeals.fractionFieldIn C := fun y hy => InvariantIdeals.mem_field_of_mem_normalizationIn hy
  have hnn : ∀ y (hy : y ∈ InvariantIdeals.normalizedBlowupChart C I a), 0 ≤ μ ⟨y, hfa y hy⟩ := by
    intro y hy
    have := hloc y hy
    rw [← hO] at this
    obtain ⟨_, hv⟩ := this
    exact hv
  have hapos : 0 < μ ⟨a, hfa a haN⟩ := by
    rcases (hnn a haN).lt_or_eq with h | h
    · exact h
    · exfalso
      have hk := addValuation_add_inv_eq_zero (InvariantIdeals.fractionFieldIn C) μ (hfa a haN) ha0
      rw [← h, zero_add] at hk
      have hinv : a⁻¹ ∈ (Statement.RationalCharts.localizationAt (InvariantIdeals.normalizedBlowupChart C I a) Q : Set E) := by
        rw [← hO]; exact ⟨inv_mem (hfa a haN), le_of_eq hk.symm⟩
      rw [InvariantIdeals.localizationAt_ideal_eq_localizationAt hQ] at hinv
      obtain ⟨a', s, hs, has⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ).1 hinv
      apply hs
      have hs0 : (s : E) ≠ 0 := fun h0 => hs (by
        have : s = 0 := Subtype.ext h0
        rw [this]; exact Q.zero_mem)
      have e : (s : E) = a * a' := by
        field_simp at has; linear_combination has
      have : s = ⟨a, haN⟩ * a' := Subtype.ext (by rw [e]; rfl)
      rw [this]
      exact Q.mul_mem_right _ (haQ ⟨a, haN⟩ rfl)
  intro x hx
  have hxa : x / a ∈ InvariantIdeals.normalizedBlowupChart C I a :=
    InvariantIdeals.blowupChart_le_normalizedBlowupChart C I hI a ha (InvariantIdeals.div_mem_blowupChart C I a (Submodule.subset_span hx))
  have e : (⟨x, InvariantIdeals.mem_fractionFieldIn_of_mem C (hI hx)⟩ : InvariantIdeals.fractionFieldIn C) =
      ⟨a, hfa a haN⟩ * ⟨x / a, hfa _ hxa⟩ := Subtype.ext (by
        show x = a * (x / a); field_simp)
  rw [e, AddValuation.map_mul]
  exact add_pos_of_pos_of_nonneg hapos (hnn _ hxa)

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem piGens_subset_idealOnChart (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {U : Model k K}
    (hUt : ff.IsFrameOpen U) {A : Subalgebra k K} (hAU : spec A ⊆ U) {B : Subalgebra k E} (hle : Statement.mapToExtension K A ≤ B) :
    piGens K X π A ⊆ Stages.idealOnChart K X π B := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  rintro p ⟨g, hgA, hgall, rfl⟩
  refine ⟨hle (Subalgebra.mem_map.2 ⟨g, hgA, rfl⟩), fun Q hQ => ?_⟩
  obtain ⟨p', hp', hl'⟩ := liesOver_of_toE_le K hle hQ
  have hR' : Desingularization.LogRegularModels.localizationAt A p' ∈ spec A := ⟨p', hp', rfl⟩
  have hR'U := hAU hR'
  have hUv : IsNormalVariety U := isNormalVariety_of_isFrameOpen K F X π ff hUt ⟨_, hR'U⟩
  have hRl : IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A p') := Seeing.isLocalSubalgebra_of_mem_isVariety hUv hR'U
  obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_mem_W K F X π ff hUt hR'U
  obtain ⟨J', -, -, hWeq, -⟩ := ff.isNormalizedBlowupModel
  have hR₀' := hR₀
  rw [hWeq] at hR₀'
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd1⟩ := hR₀'
  have hd' : Dominates (Desingularization.LogRegularModels.localizationAt A p') R₁ := dominates_trans hd hd1
  have hl1 : Stages.LiesOverPoint K B Q R₁ := dominates_trans hl' (dominates_toE K hd')
  have hg := hgall _ hR'
  rw [Seeing.pull_eq_spanIn hX π hR₁ hRl hd'] at hg
  have h1 := FrameOfVariety.spanIn_mono hl'.1 (coe_mem_spanIn_toE K hg)
  refine Submodule.span_mono ?_ h1
  rintro x ⟨g', hg', rfl⟩
  exact ⟨g', ⟨R₁, hR₁, hl1, hg'⟩, rfl⟩

def LocalizationAtCentreIsDVR : Prop :=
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
    ∀ hBW : (∀ x ∈ B, x ∈ W), IsDiscreteValuationRing (Stages.locE B (valuationCentre W B hBW))

theorem centreIsDivisorOverZ_of_localizationAtCentreIsDVR (hC : LocalizationAtCentreIsDVR K F X π) : CentreIsDivisorOverZ K F X π := by
  intro hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh hEt hgc μ hμ W hW1 hW2 B hB hle hBW
  refine ⟨hC hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh hEt hgc μ hμ W hW1 hW2 B hB hle hBW,
    ?_, ?_⟩
  all_goals
    have : CharZero k := hS.2.1
    have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
    have hX : IsNormalVariety X := hS.2.2.2.2.1
    have hUt : ff.IsFrameOpen U := hLP.1.1
    have hle0 : Statement.mapToExtension K A ≤ frameKummerChart ff A (listOnBlowup V La Mb) h :=
      fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A) hx
    have hleB : Statement.mapToExtension K A ≤ B := hle0.trans hle
  · obtain ⟨f, hf, hf0⟩ := exists_ne_zero_mem_piGens_of_isChart hS ff hUt hAh.1 hAh.2.1
    exact ⟨f, piGens_subset_idealOnChart K F X π hS ff hUt hAh.2.1 hleB hf, hf0⟩
  · have hiU : IsCoherentIdeal U i := fun A' hA' hAU' => hi A' hA' (hAU'.trans hU.1)
    have hicU : IsCosupportedIn U i (pullback ff.model ff.β) := fun R hR => hic R (hU.1 hR)
    have hcZ : IsCosupportedIn U i (pullback X π) := cosuppInZOfCosuppOverBoundary K F X π hS ff U i hUt hiU hicU
    have hcA : InvariantIdeals.sectionsOnPiece K i A ⊆ frameKummerChart ff A (listOnBlowup V La Mb) h := by
      rintro x ⟨f, hf, -, rfl⟩
      exact hle0 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)

    have hspan : ∀ y ∈ spanIn (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K i A),
        ∃ hy : y ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h), 0 < μ ⟨y, hy⟩ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact ⟨_, isReesValuation_pos_on_generators _ _ hcA μ hμ y hy⟩
      | zero => exact ⟨zero_mem _, by rw [addValuation_zero_eq_top]; exact WithTop.coe_lt_top 0⟩
      | add x y _ _ hx hy =>
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hy1, hy2⟩ := hy
        refine ⟨add_mem hx1 hy1, ?_⟩
        have e : (⟨x + y, add_mem hx1 hy1⟩ : InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
        rw [e]; exact lt_of_lt_of_le (lt_min hx2 hy2) (AddValuation.map_add _ _ _)
      | smul r x _ hx =>
        obtain ⟨hx1, hx2⟩ := hx
        have hrC : (r : E) ∈ frameKummerChart ff A (listOnBlowup V La Mb) h := hle0 r.2
        have hr1 := InvariantIdeals.mem_fractionFieldIn_of_mem _ hrC
        have hrnn : 0 ≤ μ ⟨r, hr1⟩ := InvariantIdeals.isReesValuation_nonneg _ _ hcA μ hμ ⟨r, hr1⟩ hrC
        refine ⟨by rw [Subalgebra.smul_def]; exact mul_mem hr1 hx1, ?_⟩
        have e : (⟨(r • x : E), by rw [Subalgebra.smul_def]; exact mul_mem hr1 hx1⟩ :
            InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) = ⟨r, hr1⟩ * ⟨x, hx1⟩ :=
          Subtype.ext (show r • x = (r : E) * x from (Subalgebra.smul_def r x).trans (smul_eq_mul _ _))
        rw [e, AddValuation.map_mul]
        rw [add_comm]; exact add_pos_of_pos_of_nonneg hx2 hrnn

    have hW3 : ∀ x (hx : x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) (hxW : x ∈ W),
        0 < μ ⟨x, hx⟩ → x ∈ valuationMaximalIdealSet W := by
      intro x hx hxW hpos
      refine ⟨hxW, ?_⟩
      rw [IsLocalRing.mem_maximalIdeal]
      rintro ⟨w, hw⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        have : (⟨0, hxW⟩ : W) = 0 := rfl
        rw [this] at hw; exact w.ne_zero hw
      have e := congrArg (fun y : W => (y : E)) w.mul_inv
      simp only [hw, MulMemClass.coe_mul, OneMemClass.coe_one] at e
      have e2 : (((w⁻¹ : Wˣ) : W) : E) = x⁻¹ := eq_inv_of_mul_eq_one_right e
      have hinvW : x⁻¹ ∈ W := e2 ▸ ((w⁻¹ : Wˣ) : W).2
      have hnn := hW2 _ (inv_mem hx) hinvW
      have hk := addValuation_add_inv_eq_zero _ μ hx hx0
      have := add_pos_of_pos_of_nonneg hpos hnn
      rw [hk] at this; exact lt_irrefl _ this
    have hpiW : ∀ f ∈ piGens K X π A, f ∈ valuationMaximalIdealSet W := by
      intro f hf
      obtain ⟨n, hn⟩ := pow_mem_spanIn_sectionsOnPiece_of_isCosupportedIn K X π hiU hcZ hAh.1 hAh.2.1 f hf
      have hfC : f ∈ frameKummerChart ff A (listOnBlowup V La Mb) h := hle0 (piGens_subset K X π A hf)
      have hf1 := InvariantIdeals.mem_fractionFieldIn_of_mem _ hfC
      obtain ⟨hy1, hy2⟩ := hspan _ hn
      have e : (⟨f ^ n, hy1⟩ : InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) = ⟨f, hf1⟩ ^ n := rfl
      rw [e, AddValuation.map_pow] at hy2
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0, zero_smul] at hy2; exact absurd hy2 (lt_irrefl 0)
        · exact h0
      have hpos : 0 < μ ⟨f, hf1⟩ := (InvariantIdeals.nsmul_pos_iff_withTop hn0 _).1 hy2
      have hfW : f ∈ W := hW1 f ⟨hf1, hpos.le⟩
      exact hW3 f hf1 hfW hpos
    obtain ⟨Sπ, hSπA, hSπ⟩ := piGens_coherent hS ff hUt hAh.1 hAh.2.1
    have hP : (valuationCentre W B hBW).IsPrime := Ideal.IsPrime.comap _
    rintro b ⟨hbB, hbl⟩
    have hG : (fun f : K => (f : E)) '' {f | ∃ R ∈ X, Stages.LiesOverPoint K B (valuationCentre W B hBW) R ∧ f ∈ π R} ⊆
        valuationMaximalIdealSet W := by
      rintro x ⟨g, ⟨R, hRX, hlR, hgR⟩, rfl⟩
      obtain ⟨p', hp', hl'⟩ := liesOver_of_toE_le K hleB hP
      have hR' : Desingularization.LogRegularModels.localizationAt A p' ∈ spec A := ⟨p', hp', rfl⟩
      have hR'U := hAh.2.1 hR'
      obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_mem_W K F X π ff hUt hR'U
      obtain ⟨J', -, -, hWeq, -⟩ := ff.isNormalizedBlowupModel
      have hR₀' := hR₀
      rw [hWeq] at hR₀'
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd1⟩ := hR₀'
      have hd' : Dominates (Desingularization.LogRegularModels.localizationAt A p') R₁ := dominates_trans hd hd1
      have hl1 : Stages.LiesOverPoint K B (valuationCentre W B hBW) R₁ := dominates_trans hl' (dominates_toE K hd')
      have hRR : R = R₁ := pointsUnderPrimeEqual K X hX R hRX R₁ hR₁ _ _ hP hlR hl1
      subst hRR
      have hg : g ∈ pullback X π (Desingularization.LogRegularModels.localizationAt A p') := Submodule.subset_span ⟨R, hRX, hd', hgR⟩
      rw [hSπ _ hR'] at hg
      have h1 := coe_mem_spanIn_toE K hg
      refine spanIn_subset_valuationMaximalIdealSet W (R := Statement.mapToExtension K (Desingularization.LogRegularModels.localizationAt A p'))
        (fun y hy => locE_valuationCentre_subset_valuationSubring W hBW y (hl'.1 hy)) ?_ h1
      rintro y ⟨s, hs, rfl⟩
      exact hpiW _ ⟨s, hSπA hs, fun R'' hR'' => by rw [hSπ R'' hR'']; exact Submodule.subset_span hs, rfl⟩
    obtain ⟨hbW, hbm⟩ := spanIn_subset_valuationMaximalIdealSet W (fun y hy => locE_valuationCentre_subset_valuationSubring W hBW y hy) hG (hbl _ hP)
    exact ⟨⟨b, hbB⟩, hbm, rfl⟩

theorem resolutionForListsInvariance_of_localizationAtCentreIsDVR (hb : ListedPieceLocallyGoodCover K F X π) (hEt : KummerChartIsEtaleChart K F X π) (hCh : ValuativeProperOnEtaleCharts K F X π)
    (hC : LocalizationAtCentreIsDVR K F X π) (hNC : NormalizedBlowupCompositionTrivial K F X π)
    (hNEall : FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
      (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb → ∀ CS : Stages.ChartSystem k E K,
      IsKummerChartSystem K F X π ff V La af Mb CS → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
      NonEtaleLocusOver K F X π ff V af Mb CS) :
    ResolutionForListsInvariance K F X π :=
  resolutionForListsInvariance_of_centreIsDivisorOverZ K F X π hb hEt hCh (centreIsDivisorOverZ_of_localizationAtCentreIsDVR K F X π hC) hNC hNEall

end Foliation.AllRanks.Global.FieldCriterion
