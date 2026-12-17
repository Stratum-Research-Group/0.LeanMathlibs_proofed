import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StablePrincipalizationOnWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

theorem windowWeakPrincipalizationOfPowerDictionary (k : Type u) [CommRing k] : WindowWeakPrincipalizationOfPowerDictionary k := by
  intro K _ _ p _ O _ _ _ Vp m t j F om V T ι kb _ _ A lies d hin J I₀ aa bb x' x hJ hI₀ haa hbb hxx
  obtain ⟨J', D1, hJ'⟩ := d.fl J hJ
  obtain ⟨I₀', D2, hI₀'⟩ := d.fl I₀ hI₀
  obtain ⟨aa', haa'⟩ := d.flMono aa haa
  obtain ⟨bb', hbb'⟩ := d.flMono bb hbb
  have hcomp := fun i => WindowWeakPrincipalizationOfDictionary.exists_isStable_principalization_on_window (hin i) (A i) (J' i) (I₀' i) (aa' i) (bb' i) (hJ' i).1 (hI₀' i).1
    (haa' i).1 (hbb' i).1 x' x hxx
  choose s hs hsP using hcomp
  obtain ⟨I, D, hD, hIT, hIeq⟩ := d.down s hs
  have mq : ∀ (L : IdealSheaf k K) (L' : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf (kb i) (A i).K) (E : ℕ),
      (∀ i, IsMatchedWithExponent (A i) (lies i) V L (L' i) E) → ∀ i, IsMatchedUpToPowers (A i) (lies i) V L (L' i) :=
    fun L L' E h i => ⟨E, 1, (h i).1, le_rfl, fun ζ P hl => by rw [pow_one]; exact (h i).2 ζ P hl⟩
  have mJ := mq J J' D1 (fun i => (hJ' i).2)
  have mI₀ := mq I₀ I₀' D2 (fun i => (hI₀' i).2)
  have mI : ∀ i, IsMatchedUpToPowers (A i) (lies i) V I (s i) :=
    fun i => ⟨1, D, le_rfl, hD, fun ζ P hl => by rw [pow_one, hIeq i ζ P hl]⟩
  refine ⟨I, hIT, fun P hP hπ H => ?_⟩
  obtain ⟨i, ζ, hl⟩ := d.exOver P hP
  obtain ⟨hζt, -, hζπ⟩ := d.under i ζ P hl
  have hζL : ζ ∈ (A i).F.normalizedTube := ⟨hζt, hζπ.trans hπ⟩
  have ea : (A i).idealNorm (aa' i) ζ = untiltIdealNorm V aa P := by rw [(haa' i).2.1.2 ζ P hl, pow_one]
  have eb : (A i).idealNorm (bb' i) ζ = untiltIdealNorm V bb P := by rw [(hbb' i).2.1.2 ζ P hl, pow_one]
  have pb : 0 < (A i).idealNorm (bb' i) ζ := WindowWeakPrincipalizationOfDictionary.idealNorm_pos (hin i) (A i) (hbb' i).1 hζt
  have hyp : (A i).idealNorm (aa' i) ζ ≤ x * (A i).idealNorm (bb' i) ζ → (A i).IsDominatedAt (I₀' i) (J' i) ζ ∧
      (A i).IsDominatedAt (I₀' i) (aa' i) ζ ∧ (A i).IsDominatedAt (I₀' i) (bb' i) ζ := by
    intro h
    rw [ea, eb] at h
    obtain ⟨R', hR'c, hR'snc, hR'p⟩ := (d.sncIff i I₀ J (I₀' i) (J' i) hI₀ hJ (hI₀' i).1 (hJ' i).1 (mI₀ i)
      (mJ i) ζ P hl).1 (H h)
    exact WindowWeakPrincipalizationOfDictionary.isDominatedAt_of_isSimpleNormalCrossingsAt (hin i) (A i) (hI₀' i).1 (hJ' i).1 (haa' i).1 (hbb' i).1 (haa' i).2.2
      (hbb' i).2.2 hζt hR'c hR'snc hR'p
  obtain ⟨⟨R'', hR''c, hsnc, hpr⟩, hx'⟩ := hsP i ζ hζL hyp
  have ha : ∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R :=
    (d.sncIff i I J (s i) (J' i) hIT hJ (hs i) (hJ' i).1 (mI i) (mJ i) ζ P hl).2 ⟨R'', hR''c, hsnc, hpr⟩
  refine ⟨ha, fun h' => ?_⟩
  have hle : untiltIdealNorm V aa P ≤ x * untiltIdealNorm V bb P :=
    h'.trans (by rw [← eb]; exact mul_le_mul_of_nonneg_right hxx.le pb.le)
  obtain ⟨hS1, hS2⟩ := hx' (by rw [ea, eb]; exact h')
  exact ⟨(d.ballIff i I₀ I (I₀' i) (s i) hI₀ hIT (hI₀' i).1 (hs i) (mI₀ i) (mI i) ζ P hl
      (fun R hR hc => (H hle R hR hc).1)).2 hS1,
    (d.ballIff i I I₀ (s i) (I₀' i) hIT hI₀ (hs i) (hI₀' i).1 (mI i) (mI₀ i) ζ P hl
      (fun R hR hc => (ha R hR hc).1)).2 hS2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
