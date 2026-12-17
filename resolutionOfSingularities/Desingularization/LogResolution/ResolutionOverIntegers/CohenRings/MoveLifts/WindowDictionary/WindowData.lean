import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}
def WindowData (κ : Type u) [Field κ] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t)
    (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) : Prop :=
  SupremumWindowHypotheses F om stab V T ∧ Nonempty (PowerMatchedWindowDictionaryData κ F om V T)
end
def WindowConditionsOfWindowData (Λ : Type u) [CommRing Λ] (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
  [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
  (om : UntiltPointRel Vp Λ K t) (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K),
  WindowData κ F om stab V T → CharPosWindowHypotheses κ → WindowConditions F om stab V T
section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
def WindowDataExistsOfFrameOverBaseChain : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (l : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    WindowPremises Λ p κ t F₀ (some N) Vp → BoundaryContainsParameters X'.F t → TubeCoveredByUntiltPoints Vp t X'.F → MonicPolynomialsHaveRoots Vp →
    ∀ V T r₀, WindowHypotheses (p := p) X'.F (fun V => IsEquivariant Vp t (some N) X' V) V T r₀ → IsBoundaryNonemptyConnected X'.F V →
      WindowData κ X'.F (fun P Q : UntiltPoint Vp Λ K' t => IsMove (some N) X' P Q true) (fun V J => IsStableOn Vp t (some N) X' V V J) V T
def WindowDataExistsOfTorusFrame : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : InvertibleBoundaryVariety Λ K j p t)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp → Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp → TubeCoveredByUntiltPoints Vp t F.toEquivariantBoundaryVariety → MonicPolynomialsHaveRoots Vp →
    ∀ V T r₀, WindowHypotheses (p := p) F.toEquivariantBoundaryVariety (fun _ => True) V T r₀ → IsBoundaryNonemptyConnected F.toEquivariantBoundaryVariety V →
      WindowData κ F.toEquivariantBoundaryVariety (fun _ _ : UntiltPoint Vp Λ K t => False) (fun V J => IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π)) V T
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
