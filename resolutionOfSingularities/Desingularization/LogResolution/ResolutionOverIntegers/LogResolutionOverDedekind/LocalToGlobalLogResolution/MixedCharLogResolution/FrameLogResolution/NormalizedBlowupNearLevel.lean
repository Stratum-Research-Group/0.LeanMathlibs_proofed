import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset {T : Subalgebra k K} {s : Set K} (hs : s ⊆ T) : spanIn T s ⊆ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs hy
  | zero => exact T.zero_mem
  | add y z _ _ hy hz => exact T.add_mem hy hz
  | smul t y _ hy => exact T.mul_mem t.2 hy

theorem subset_of_isCoherentIdeal {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {T : Subalgebra k K}
    (hT : T ∈ X) : J T ⊆ T := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  rw [hXs] at hT
  obtain ⟨A, hA, hTA⟩ := Set.mem_iUnion₂.mp hT
  have hAX : spec A ⊆ X := by
    rw [hXs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hch A hA) hAX
  rw [hJS T hTA]
  obtain ⟨P, -, rfl⟩ := hTA
  exact spanIn_subset (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ (hSA hx)))

theorem exists_isCentredAt_mem_normalizedBlowup (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.BlowupModelProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K}
    {J : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K} (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (hinv : F.G.IsCoveredByHomogeneousCharts V)
    (hJ : F.IsAdmissibleIdeal V J) (hw : w ∈ F.tube F.X) (hR : R ∈ V) (hc : w.IsCentredAt R) : ∃ R' ∈ normalizedBlowup V J, w.IsCentredAt R' := by
  have hcu := hM.closeUp K j F W V J hW hVW ⟨R, hR⟩ hinv hJ
  have hW' := hM.isBlowupModel_normalizedBlowup hW hcu.1
  obtain ⟨R', ⟨hR'm, hc'⟩, -⟩ := hM.centre hW' hw
  obtain ⟨R₁, hR₁, hd⟩ := TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR'm
  have hc1 := TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hc' hd
  have heq : R₁ = R := (hM.centre hW hw).unique ⟨hR₁, hc1⟩ ⟨hVW.1 hR, hc⟩
  have hres := hN.res (hM.var hW).1 hcu.1.1 hVW
  have hcg : normalizedBlowup V (extendByClosure V J) = normalizedBlowup V J := hN.congr (fun R hR => hcu.2 R hR)
  refine ⟨R', ?_, hc'⟩
  rw [← hcg, hres.1]
  exact ⟨hR'm, R, hR, heq ▸ hd⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem normalizedBlowupEqLogBlowupNearLevel : NormalizedBlowupEqLogBlowupNearLevel.{u} p := by
  intro K _ _ _ h _ aH bH _ hbQ r n hr VH VH1 V0 j0 hj0 hVH _ hlog hW1ex hV0H' hV0V1 hnear hoff S hST
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties.{u} p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizedBlowupProperties.{u} p
  set F := h.FH
  obtain ⟨J, hJi, -, hcos, rfl⟩ := hlog
  have hXm : F.IsBlowupModel F.X := (hM.self F).1
  have huX : ∀ {w : LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}, w ∈ F.tube F.X → T ∈ F.X →
      w.IsCentredAt T → ∀ R ∈ F.X, w.IsCentredAt R → R = T :=
    fun hwt hTX hcT R hR hc => (hM.centre hXm hwt).unique ⟨hR, hc⟩ ⟨hTX, hcT⟩
  have key : ∀ S₁ ∈ normalizedBlowup VH J, ∀ T ∈ levelOpen F VH aH bH r n, Dominates S₁ T → S₁ ∈ V0 := by
    intro S₁ hS₁ T hT hd
    by_cases h1 : (1 : h.KH) ∈ pullback F.X F.π S₁
    · exact hoff S₁ hS₁ h1
    obtain ⟨W1, hW1, hV1W1⟩ := hW1ex
    obtain ⟨w, hwL, hwR, hwc⟩ := (hM.surj hW1 (hV1W1.1 hS₁)).2 h1
    have hwt : w ∈ F.tube F.X := hwL.1
    have hcT := TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hwc hd
    have hTX : T ∈ F.X := hVH.1 hT.1
    have hlev : w ∈ sublevelSet F aH bH (Real.exp (-((n : ℝ) / r))) :=
      ⟨hwL, idealNorm_le_exp_mul_of_pullback_add_eq hwR hwL.2 hTX hcT (huX hwt hTX hcT) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds.subset_of_isCoherentIdeal F.var hbQ.1 hTX)
        (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds.subset_of_isCoherentIdeal F.var F.idl hTX) hr hT.2⟩
    obtain ⟨-, O, -, hCO, hOL⟩ := hnear
    obtain ⟨-, -, R, hR, hcR⟩ := hOL ⟨hCO hlev, hwL⟩
    have he := (hM.centre hW1 hwt).unique ⟨hV1W1.1 (hV0V1.1 hR), hcR⟩ ⟨hV1W1.1 hS₁, hwc⟩
    exact he ▸ hR
  obtain ⟨T, hT, hd⟩ := hST
  constructor
  · intro hS
    have hWm : F.IsBlowupModel (normalizedBlowup F.X j0) := ⟨j0, hj0, rfl⟩
    obtain ⟨⟨w, hwt, -, hwc⟩, -⟩ := hM.surj hWm hS
    have hcT := TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hwc hd
    have hTX : T ∈ F.X := hVH.1 hT.1
    obtain ⟨S₁, hS₁, hc₁⟩ := exists_isCentredAt_mem_normalizedBlowup hN hM hXm hVH (NormalizationAtCenters.isCoveredByHomogeneousCharts_zero F.G hVH.2)
      ⟨hJi, NormalizationAtCenters.isHomogeneousIdeal_zero F.G hJi, hcos⟩ hwt hT.1 hcT
    obtain ⟨R, hR, hd₁⟩ := TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hS₁
    obtain rfl := huX hwt hTX hcT R (hVH.1 hR) (TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hc₁ hd₁)
    have hS₁V0 := key S₁ hS₁ R hT hd₁
    have he := (hM.centre hWm hwt).unique ⟨hV0H'.1 hS₁V0, hc₁⟩ ⟨hS, hwc⟩
    exact he ▸ hS₁
  · intro hS
    exact hV0H'.1 (key S hS T hT hd)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
