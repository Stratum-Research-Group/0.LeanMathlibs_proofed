import Foliation.AllRanks.Global.FieldCriterion.CentreIsDivisorFromDVR
import Foliation.AllRanks.Global.FieldCriterion.LocalizationDVRContainingValuationRing

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

section GenP7

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_of_intermediateField_le {K K1 : IntermediateField k E} (hKK1 : ∀ a : K, (a : E) ∈ K1) {x : E}
    (hx : IsIntegral K x) : IsIntegral K1 x := by
  obtain ⟨p, hpm, hp⟩ := hx
  have hle : K ≤ K1 := fun a ha => hKK1 ⟨a, ha⟩
  let φ : K →+* K1 := (IntermediateField.inclusion hle).toRingHom
  refine ⟨p.map φ, hpm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap K1 E).comp φ = algebraMap K E := RingHom.ext (fun _ => rfl)
  rw [this]; exact hp

theorem locE_valuationCentre_le (W : ValuationSubring E) (B : Subalgebra k E) (hBW : ∀ x ∈ B, x ∈ W) :
    ∀ x ∈ Stages.locE B (valuationCentre W B hBW), x ∈ W := by
  have hP : (valuationCentre W B hBW).IsPrime := Ideal.IsPrime.comap _
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hP).1 hx
  have hbW := hBW b b.2
  have hunit : IsUnit (⟨(b : E), hbW⟩ : W) := by
    by_contra h
    apply hb
    exact Ideal.mem_comap.2 ((IsLocalRing.mem_maximalIdeal _).2 h)
  obtain ⟨u, hu⟩ := hunit
  have hinv : (b : E)⁻¹ = (((u⁻¹ : Wˣ) : W) : E) := by
    have h1 : (b : E) * (((u⁻¹ : Wˣ) : W) : E) = 1 := by
      have h' : (⟨(b : E), hbW⟩ : W) * ((u⁻¹ : Wˣ) : W) = 1 := by rw [← hu]; exact Units.mul_inv u
      exact congrArg Subtype.val h'
    exact (eq_inv_of_mul_eq_one_right h1).symm
  rw [div_eq_mul_inv, hinv]
  exact mul_mem (hBW a a.2) (((u⁻¹ : Wˣ) : W)).2

end GenP7

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def ReesValuationRingLeLocalizationAtCentre : Prop :=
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
      ∀ x ∈ InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) μ, x ∈ Stages.locE B (valuationCentre W B hBW)

theorem localizationAtCentreIsDVR_of_reesValuationRingLeLocalizationAtCentre (hO : ReesValuationRingLeLocalizationAtCentre K F X π) : LocalizationAtCentreIsDVR K F X π := by
  intro hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh hEt hgc μ hμ W hW1 hW2 B hB hle hBW
  have : CharZero k := hS.2.1
  haveI : Algebra.IsAlgebraic K E := hS.2.2.2.1
  have hOC := hO hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh hEt hgc μ hμ W hW1 hW2 B hB hle hBW
  have hP : (valuationCentre W B hBW).IsPrime := Ideal.IsPrime.comap _
  have hsurj : ∀ n : ℤ, ∃ f, μ f = n := hμ.1.2.1

  have hKK1 : ∀ a : K, (a : E) ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h) := by
    intro a
    obtain ⟨x, hx, y, hy, -, hxy⟩ := hEt.2.1 a
    rw [hxy]
    exact div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem _ hx) (InvariantIdeals.mem_fractionFieldIn_of_mem _ hy)
  have hint : ∀ x : E, IsIntegral (InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) x := fun x =>
    isIntegral_of_intermediateField_le hKK1 (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hK1B : ∀ x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h), x ∈ IntermediateField.adjoin k (B : Set E) :=
    fun x hx => IntermediateField.adjoin.mono k _ _ (fun y hy => hle hy) hx
  obtain ⟨ϖ, hϖ⟩ := hsurj 1
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, AddValuation.map_zero] at hϖ; exact WithTop.top_ne_coe hϖ
  refine locE_isDiscreteValuationRing_of_valuationRingIn_le hB.1 _ hK1B hint hP μ hsurj hOC ⟨((ϖ⁻¹ : _) : E), (ϖ⁻¹).2, fun hmem => ?_⟩
  have hW := locE_valuationCentre_le W B hBW _ hmem
  have h0 := hW2 _ (ϖ⁻¹).2 hW
  have hinv := addValuation_inv_eq_neg μ hϖ0 hϖ
  have e : (⟨((ϖ⁻¹ : _) : E), (ϖ⁻¹).2⟩ : InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) = ϖ⁻¹ := rfl
  rw [e, hinv] at h0
  have : (0 : ℤ) ≤ -1 := by exact_mod_cast h0
  omega

end Foliation.AllRanks.Global.FieldCriterion
