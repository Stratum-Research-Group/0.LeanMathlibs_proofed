import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowWithoutOpenMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
namespace WittBaseHypotheses
theorem windowHypotheses_without_equivariance {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {eqv : PointSpace k K → Prop} {V : PointSpace k K} {T : IdealSheaf k K} {r₀ : ℕ} (h : WindowHypotheses (p := p) F eqv V T r₀) :
    WindowHypotheses (p := p) F (fun _ => True) V T r₀ := by
  obtain ⟨h1, h2, h3, _, h5⟩ := h
  exact ⟨h1, h2, h3, trivial, h5⟩
end WittBaseHypotheses

theorem windowConditionsOfWindowData_of_powerDictionary (Λ : Type u) [CommRing Λ] (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] (h2 : WindowSupBoundOfPowerDictionary Λ) (h3w : WindowWeakPrincipalizationOfPowerDictionary Λ)
    (h3p : WindowPrincipalizationOfPowerDictionary Λ) : WindowConditionsOfWindowData Λ κ := by
  intro K _ _ p _ O _ _ _ Vp m t j F om stab V T hs hin
  obtain ⟨h1, ⟨d⟩⟩ := hs
  exact ⟨supremumWindowOfHypotheses Λ K Vp F om stab V T h1, h2 K Vp t F om V T d.ι (fun _ => κ) d.A d.lies d.dict (fun _ => hin),
    h3w K Vp t F om V T d.ι (fun _ => κ) d.A d.lies d.dict (fun _ => hin),
    h3p K Vp t F om V T d.ι (fun _ => κ) d.A d.lies d.dict (fun _ => hin)⟩

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FFiniteCharPos κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem windowProposition_of_windowConditions (hAt : WindowConditionsOfWindowData Λ κ) (hComp : WindowConditionsOfConnectedBoundaryOverBase Λ p κ red s t φ) (hInv : HomogeneousNormConstAlongOpenMoves Λ)
    (hBase : FrobeniusLiftBase Λ p κ red s t φ → ChartAxioms Λ) (hSome : WindowDataExistsOfFrameOverBaseChain Λ p κ red s t φ) (hT : WindowDataExistsOfTorusFrame Λ p κ red s t φ) (hIn : CharPosWindowHypotheses κ) :
    WindowPropositionWithoutLevelIdeals Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N? l X' O _ _ _ Vp hPrem hSC hBig hAC V T r₀ hW
  refine hComp hB K K' F₀ N? l X' O Vp hPrem hSC hBig hAC ?_ V T r₀ hW
  intro V T r₀ hW hZ
  cases N? with
  | some N => exact hAt K' Vp X'.F _ _ V T (hSome hB K K' F₀ N l X' O Vp hPrem hSC hBig hAC V T r₀ hW hZ) hIn
  | none =>
    refine windowConditionsWithoutOpenMoves Λ K K' F₀.toEquivariantBoundaryVariety l X' p O Vp t V T r₀ hW (hInv K K' F₀.toEquivariantBoundaryVariety l X' p O Vp t V T r₀ hW) ?_
    exact hAt K' Vp X'.F _ _ V T (hT hB K' l ⟨X'.F, X'.pEq.trans F₀.pe, hSC,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase (hBase hB) F₀.pinv X'⟩ O Vp hPrem.2.2.1 hPrem.2.2.2.1
      hPrem.2.2.2.2 hBig hAC V T r₀ (WittBaseHypotheses.windowHypotheses_without_equivariance hW) hZ) hIn

theorem torusWindowProposition_of_windowConditions (hAt : WindowConditionsOfWindowData Λ κ) (hComp : WindowConditionsOfConnectedBoundaryTorus Λ p κ red s t φ) (hT : WindowDataExistsOfTorusFrame Λ p κ red s t φ)
    (hIn : CharPosWindowHypotheses κ) : TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ := by
  intro hB K _ _ _ j F O _ _ _ Vp h1 h2 h3 hBig hAC V T r₀ hW
  refine hComp hB K j F O Vp h1 h2 h3 hBig hAC ?_ V T r₀ hW
  intro V T r₀ hW hZ
  exact hAt K Vp F.toEquivariantBoundaryVariety _ _ V T (hT hB K j F O Vp h1 h2 h3 hBig hAC V T r₀ hW hZ) hIn
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
