import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.IdealPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace WindowWeakPrincipalizationOfDictionary
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

section
variable {kb : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hin : CharPosWindowHypotheses kb)
include hin

theorem seeingProperties : SeeingProperties kb := hin.2.2.2.1
theorem centerProperties : CenterAndPrincipalityProperties kb := hin.2.2.2.2.1
theorem logBlowupProperties : LogBlowupProperties kb := hin.2.2.2.2.2
theorem seeingPropertiesExtension : ExistsStableLogRefinementPrincipalAtCenter kb := hin.2.2.1.2.2.2.2.2.2.1
theorem simpleNormalCrossingsRefinement : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StableSncRefinement kb := hin.2.2.1.2.2.2.2.2.2.2.1
theorem localResolutionHypotheses : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LocalResolutionHypotheses kb := hin.2.2.1.2.2.2.2.2.2.2.2

variable (A : LocalizedFrame kb)

theorem isStable_powIdeal {s : IdealSheaf kb A.K} (hs : A.IsStable s) (n : ℕ) : A.IsStable (powIdeal s n) :=
  (((seeingProperties hin).st A).2.2 s s hs hs).2.2 n

theorem idealNorm_powIdeal_of_isStable {s : IdealSheaf kb A.K} (hs : A.IsStable s) (w : A.Point) {n : ℕ} (hn : 1 ≤ n) :
    A.idealNorm (powIdeal s n) w = A.idealNorm s w ^ n :=
  idealNorm_powIdeal A.F.var hs.1.1 w hn

theorem idealNorm_pos {s : IdealSheaf kb A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space) : 0 < A.idealNorm s w := by
  obtain ⟨-, -, R, hR, hc⟩ := id hw
  obtain ⟨f, hf, hpos⟩ := (localResolutionHypotheses hin).np _ _ A.F s hs.1 w hw R hR hc
  exact hpos.trans_le (toFun_le_idealNorm A.F.var hs.1.1 w hR hc hf)

theorem isLogRegular_of_isSimpleNormalCrossingsAt {K : Type u} [Field K] [Algebra kb K] {π : IdealSheaf kb K} {R : Subalgebra kb K}
    (h : IsSimpleNormalCrossingsAt π R) : IsLogRegular π R := by
  obtain ⟨C, -⟩ := h
  exact ⟨C⟩

theorem isPrincipalAt_of_mem_normalizedBlowup {s a : IdealSheaf kb A.K} (hs : A.IsStable s)
    (hX : ∀ R ∈ A.space, IsPrincipalAt (pullback A.space a) R) {R' : Subalgebra kb A.K} (hR' : R' ∈ normalizedBlowup A.space s) :
    IsPrincipalAt (pullback A.space a) R' := by
  obtain ⟨J₀, hJ₀, hXe⟩ := (localResolutionHypotheses hin).sm _ _ A.F
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hD⟩ := id hR'
  have hR₀' : R₀ ∈ normalizedBlowup A.F.X J₀ := hXe ▸ hR₀
  exact (centerProperties hin).pr_up hJ₀ hs.1 hR₀' hR' hD (hX R₀ hR₀)

theorem isDominatedAt_of_isSimpleNormalCrossingsAt {s J a b : IdealSheaf kb A.K} (hs : A.IsStable s) (hJ : A.IsStable J) (ha : A.IsStable a) (hb : A.IsStable b)
    (haX : ∀ R ∈ A.space, IsPrincipalAt (pullback A.space a) R) (hbX : ∀ R ∈ A.space, IsPrincipalAt (pullback A.space b) R)
    {w : A.Point} (hw : w ∈ A.F.tube A.space) {R : Subalgebra kb A.K} (hR : IsCenterOnBlowup A.F s w R) (hsnc : IsSimpleNormalCrossingsAt A.boundaryIdeal R)
    (hpr : IsPrincipalAt (pullback A.space J) R) : A.IsDominatedAt s J w ∧ A.IsDominatedAt s a w ∧ A.IsDominatedAt s b w := by
  have hg : IsLogRegularAtCenter A.F s w := ⟨R, hR, isLogRegular_of_isSimpleNormalCrossingsAt hin hsnc⟩
  exact ⟨(centerProperties hin).pr_see A.pp hs.1 hJ.1 hw hg ⟨R, hR, hpr⟩,
    (centerProperties hin).pr_see A.pp hs.1 ha.1 hw hg ⟨R, hR, isPrincipalAt_of_mem_normalizedBlowup hin A hs haX hR.1⟩,
    (centerProperties hin).pr_see A.pp hs.1 hb.1 hw hg ⟨R, hR, isPrincipalAt_of_mem_normalizedBlowup hin A hs hbX hR.1⟩⟩

end

end WindowWeakPrincipalizationOfDictionary
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
