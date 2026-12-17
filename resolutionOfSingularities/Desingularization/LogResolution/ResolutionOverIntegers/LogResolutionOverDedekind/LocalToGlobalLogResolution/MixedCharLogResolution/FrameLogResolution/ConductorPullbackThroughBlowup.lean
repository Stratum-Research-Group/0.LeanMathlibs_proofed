import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelConductorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentResidueChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.HomogeneousRankZero
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart

theorem dominates_trans {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S T T' : Subalgebra k K}
    (h1 : Dominates S T) (h2 : Dominates T T') : Dominates S T' :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

section
variable {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem image_mem_of_isOpenSubspace_of_le_component (h : ComponentSetting.{u} p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hV : IsOpenSubspace V h.Wa)
    {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) (hRO : R ≤ h.O) : residueSubalgebra h.O h.ρ R ∈ h.closure := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  obtain ⟨A, hA, hRA, hAV⟩ := hV.2 R hR
  obtain ⟨hRl, hAR, hfr⟩ := hB.spec_iff.1 hRA
  refine ⟨A, hA, hAV.trans hV.1, hAR.trans hRO, ?_⟩
  rw [hB.spec_iff]
  refine ⟨AdmissibleIdealPullback.isLocalSubalgebra_imagePoint h.ρ hRO hRl, fun z ⟨x, hxA, e⟩ => ⟨x, hAR hxA, e⟩, ?_⟩
  rintro _ ⟨x, hxR, rfl⟩
  obtain ⟨a, ha, b, hb, hbU, hx⟩ := hfr (x : K) hxR
  obtain ⟨hbR, hb0, hbi⟩ := hbU
  have hbiO : (b : K)⁻¹ ∈ h.O := hRO hbi
  let a' : h.O := ⟨a, hAR.trans hRO ha⟩
  let b' : h.O := ⟨b, hAR.trans hRO hb⟩
  have hmul : h.ρ b' * h.ρ ⟨_, hbiO⟩ = 1 := by
    rw [← map_mul, ← map_one h.ρ]; congr 1; apply Subtype.ext; simp [b', hb0]
  have hρb0 : h.ρ b' ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  refine ⟨h.ρ a', ⟨a', ha, rfl⟩, h.ρ b', ⟨b', hb, rfl⟩, ⟨⟨b', hbR, rfl⟩, hρb0, ?_⟩, ?_⟩
  · rw [inv_eq_of_mul_eq_one_right hmul]; exact ⟨⟨_, hbiO⟩, hbi, rfl⟩
  · have e : x * b' = a' := Subtype.ext (by
      show (x : K) * b = a
      rw [hx]; field_simp)
    have e2 := congrArg h.ρ e
    rw [map_mul] at e2
    exact eq_div_of_mul_eq hρb0 e2

end

theorem conductorPullbackThroughBlowup : ConductorPullbackThroughBlowup.{u} p := by
  intro K _ _ _ h _ j0 _ S hS
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  obtain ⟨T, hT, -, -, -, A', -, hSA', hST⟩ := id hS
  have hSl : IsLocalSubalgebra S := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CoherentIdealSheaf.isLocalSubalgebra_of_mem_spec hB hSA'
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CoherentIdealSheaf.pullback_eq_spanIn_of_dominates hB (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.torusGradingAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p) h.FH.var hT hSl hST]
  show spanIn S (spanIn T _) = spanIn S _
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CoherentIdealSheaf.spanIn_spanIn_of_le hST.1]
  congr 1
  ext f
  constructor
  · rintro ⟨T', hT', hTT', hf⟩
    exact ⟨T', hT', dominates_trans hST hTT', hf⟩
  · rintro ⟨T', hT', hST', hf⟩
    refine ⟨T', hT', ?_, hf⟩
    have hTn : T ∈ normalizedClosure h.Wa h.O h.ρ := h.hfr.1 ▸ hT
    obtain ⟨A, hA, hAW, hAO, hTA⟩ := hTn
    obtain ⟨hTl, hBT, -⟩ := hB.spec_iff.1 hTA
    have hBT' : residueSubalgebra h.O h.ρ A ≤ T := fun x hx => hBT (Algebra.subset_adjoin (isIntegral_algebraMap (R := residueSubalgebra h.O h.ρ A) (A := h.KH) (x := ⟨x, hx⟩)))
    obtain ⟨T0, ⟨hT0, hd0⟩, -⟩ := hB.centre hTl hBT'
    obtain ⟨R0, hR0, hR0O, e0⟩ := ConductorOfNormalization.exists_mem_spec_of_mem_spec_residueSubalgebra hAO hT0
    obtain ⟨A1, hA1, hA1W, hA1O, hT'1⟩ := hT'
    obtain ⟨R1, hR1, hR1O, e1⟩ := ConductorOfNormalization.exists_mem_spec_of_mem_spec_residueSubalgebra hA1O hT'1
    have e := ConductorOfNormalization.eq_of_dominates_residueSubalgebra (hA1W hR1) (hAW hR0) hR1O hR0O hSl (e1 ▸ hST') (e0 ▸ dominates_trans hST hd0)
    rw [e1, e, ← e0]; exact hd0

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart
