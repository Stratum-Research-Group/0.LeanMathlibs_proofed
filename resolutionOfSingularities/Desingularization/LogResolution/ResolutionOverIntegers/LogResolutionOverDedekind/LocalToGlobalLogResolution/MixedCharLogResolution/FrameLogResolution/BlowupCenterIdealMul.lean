import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SpanInProducts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizationAndRadical
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StructureOfStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupCenterIdealMonomial

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem eq_of_dominates_of_mem {X : PointSpace k K} (hX : IsNormalVariety X) {R₁ R R' : Subalgebra k K} (hloc : IsLocalSubalgebra R₁) (hR : R ∈ X)
    (hR' : R' ∈ X) (h1 : Dominates R₁ R) (h2 : Dominates R₁ R') : R = R' := by
  obtain ⟨O, hO, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.exists_isValuationSubalgebra_dominates hloc
  exact hX.2 R hR R' hR' O hO (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.dominates_trans hd h1)
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.dominates_trans hd h2)

theorem spanIn_subset_of_subset {T : Subalgebra k K} {s : Set K} (hs : s ⊆ T) : spanIn T s ⊆ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs hy
  | zero => exact T.zero_mem
  | add y z _ _ hy hz => exact T.add_mem hy hz
  | smul t y _ hy => exact T.mul_mem t.2 hy

theorem isCoherentIdeal_apply_subset {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {T : Subalgebra k K}
    (hT : T ∈ X) : J T ⊆ T := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  rw [hXs] at hT
  obtain ⟨A, hA, hTA⟩ := Set.mem_iUnion₂.mp hT
  have hAX : spec A ⊆ X := by
    rw [hXs]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hch A hA) hAX
  rw [hJS T hTA]
  obtain ⟨P, -, rfl⟩ := hTA
  exact spanIn_subset_of_subset (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ (hSA hx)))

theorem isLocalSubalgebra_and_isNormal_of_mem (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {S : Subalgebra k K} (hS : S ∈ X) : IsLocalSubalgebra S ∧ IsNormal S := by
  obtain ⟨C, hC, hSC, -⟩ := hv.pt hX hS
  have h := hb.pt ⟨C, hC, hSC⟩
  exact ⟨h.1, h.2.1⟩

theorem normalization_eq_self_of_mem (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {S : Subalgebra k K} (hS : S ∈ X) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S = S :=
  le_antisymm (NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_le hb le_rfl (isLocalSubalgebra_and_isNormal_of_mem hb hv hX hS).2) (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization S)

theorem isSncWithDivisors_congr {π₁ π₂ : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K}
    (hπ : π₁ R = π₂ R) (h : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π₁ D R) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π₂ D R := by
  have e : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π₁ D R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π₂ D R := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors, idealMul, hπ]
  refine ⟨?_, h.2⟩
  have h1 := h.1
  first
    | exact e ▸ h1
    | (rw [← e]; exact h1)
    | (unfold IsSncAt at h1 ⊢; rw [← e]; exact h1)
    | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.Snc at h1 ⊢; rw [← e]; exact h1)
    | simpa [e] using h1

end

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u}
  [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem blowupCenterIdeal_eq_idealMul (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    (hMM : IsCoherentIdeal h.FH.X MM) {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hS : S ∈ h.FH.X) :
    h.blowupCenterIdeal MM S = idealMul h.FH.π MM S := by
  have hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S = S :=
    normalization_eq_self_of_mem (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p) h.FH.var hS
  have hπa : h.boundaryIdealOnClosure S = h.FH.π S := (h.hfr.2.1 S hS).symm
  have hC : conductor S = (S : Set h.KH) := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      refine ⟨hx, fun y hy => ?_⟩
      rw [hN] at hy
      exact S.mul_mem hx hy
  have hO : normalizationPushforward h.FH.X MM S = MM S := by
    ext y
    constructor
    · exact fun hy => hy.2 S hS ⟨le_rfl, fun _ hz => hz⟩
    · intro hy
      refine ⟨?_, fun S' hS' hd => ?_⟩
      · rw [hN]
        exact isCoherentIdeal_apply_subset h.FH.var hMM hS hy
      · have e : S' = S := eq_of_dominates_of_mem h.FH.var
          (isLocalSubalgebra_and_isNormal_of_mem (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p) h.FH.var hS').1
          hS' hS ⟨le_rfl, fun _ hz => hz⟩ hd
        rw [e]
        exact hy
  show boundaryConductorIdeal h.FH.X h.boundaryIdealOnClosure MM S = _
  unfold boundaryConductorIdeal
  rw [hN, hπa, hC, hO]
  unfold idealMul spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, c, hc, y, hy, rfl⟩
    have e : a * c * y = c * (a * y) := by ring
    rw [e]
    exact mul_mem_spanIn hc (mem_spanIn_of_mem ⟨a, ha, y, hy, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mem_spanIn_of_mem ⟨a, ha, 1, S.one_mem, b, hb, by ring⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupCenterIdealMonomial
