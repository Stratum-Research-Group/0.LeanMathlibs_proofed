import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogStepPreservation
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LogStepPreservation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} {r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.RadiusTorsorFrame T i r₀) (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.exists_step_preserving_invariant {n : ℕ} {I ψn ψd : IdealSheaf k (T.Kf i)} {Dn Dd : ℕ} {U₀ : Set (LocalSeminorm k (T.Kf i))}
    {U : Fin n → Set (LocalSeminorm k (T.Kf i))} {M : ℕ} {lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂} {d₀ d : LogBlowupTower.TowerLevel (k := k) D.K₂ n}
    {x x' : ℝ} (hC : HasCenterStepBlowup D V tb I) (hL : LeafStepAt D V tb I ψn ψd Dn Dd) (hE : EqualisationAt D V tb) (hK : PreservedByLogStep D V tb I)
    (hctx : RadiusTorsorTower.TorsorLiftConditions D V tb I U₀ U M lift) (hx : x' < x) (hinv : RadiusTorsorTower.TowerInvariant D V tb I ψn ψd Dn Dd U₀ U lift x d₀ d) :
    ∃ d' : LogBlowupTower.TowerLevel (k := k) D.K₂ n, RadiusTorsorTower.IsTowerStep D V tb I d₀ d d' ∧ RadiusTorsorTower.TowerInvariant D V tb I ψn ψd Dn Dd U₀ U lift x' d₀ d' := by
  obtain ⟨h0, hl, hO, hU0, hUl⟩ := hinv
  obtain ⟨-, hlift, -⟩ := hctx
  obtain ⟨I', J₀, D₀, hts0, hJ0, hk0, hcen0⟩ := hC d₀.W0 d.W0 h0
  have hleaf : ∀ l : Fin n, ∃ (Il Jl : IdealSheaf k D.K₂) (Dl : ℕ) (W' : PointSpace k D.K₂),
      StablePrincipalization.IsTowerLevel D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (d.W l) W' (pullback (d₀.W l) (RadiusTorsorTower.radiusVarIdeal D)) (pullback (d₀.W l) (RadiusTorsorTower.pullToTorsor D I)) Il Jl Dl ∧
      (∀ R ∈ W', IsPrincipalAt (pullback (d.W l) Jl) R) ∧ (∀ w ∈ U l, ∃ R ∈ W', (lift w).IsCentredAt R) ∧
      ∀ w ∈ U l, logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ x' → IsMutuallyConstant D V tb (normalizedBlowup d.W0 I') W' (lift w) := fun l =>
    hL d₀.W0 d.W0 (d₀.W l) (d.W l) (d.Oc l) I' J₀ D₀ (U l) lift x' x h0 (hl l).1 (hl l).2 (hO l).1 (hO l).2.1
      (hO l).2.2 hts0 hJ0 (fun w hw => hlift w (Or.inr ⟨l, hw⟩)) (hUl l).1 (hUl l).2 hx
  choose Il Jl Dl W' htsl hJl hcl hmut using hleaf
  have hK0 := hK d₀.W0 d.W0 (normalizedBlowup d.W0 I') I' J₀ D₀ h0 hts0
  have hKl := fun l => hK (d₀.W l) (d.W l) (W' l) (Il l) (Jl l) (Dl l) (hl l).1 (htsl l)
  obtain ⟨mm₀, mm, Oc, hm0, hml, hOc⟩ := hE n (normalizedBlowup d.W0 I') W'
    (fun l => {w₂ | ∃ w ∈ U l, logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ x' ∧ w₂ = lift w}) hK0.1 (fun l => (hKl l).1) (by
      rintro l _ ⟨w, hw, hlg, rfl⟩
      refine ⟨(hlift w (Or.inr ⟨l, hw⟩)).1, ?_, hcl l w hw, hmut l w hw hlg⟩
      obtain ⟨R, hR, hc⟩ := (hUl l).2 w hw (le_of_lt (lt_of_le_of_lt hlg hx))
      exact hcen0 _ (hlift w (Or.inr ⟨l, hw⟩)).1 ⟨R, (hO l).1.1 hR, hc⟩)
  have hK0' := hK0.2 mm₀ hm0.1 hm0.2
  have hKl' := fun l => (hKl l).2 (mm l) (hml l).1 (hml l).2
  refine ⟨⟨normalizedBlowup (normalizedBlowup d.W0 I') mm₀, fun l => normalizedBlowup (W' l) (mm l), Oc⟩, ⟨?_, fun l => ?_⟩, ?_⟩
  · exact ⟨I', J₀, mm₀, D₀, normalizedBlowup d.W0 I', hts0, hm0.1.1, hm0.1.2.1, hm0.1.2.2.1, rfl, hK0'.2.1 J₀ hJ0,
      fun _ => ⟨rfl, hk0⟩⟩
  · exact ⟨Il l, Jl l, mm l, Dl l, W' l, htsl l, (hml l).1.1, (hml l).1.2.1, (hml l).1.2.2.1, rfl,
      (hKl' l).2.1 (Jl l) (hJl l), fun h => absurd h Bool.false_ne_true⟩
  · refine ⟨hK0'.1, fun l => ⟨(hKl' l).1, fun R hR =>
        ⟨(hKl' l).2.2.1 _ (fun R hR => ((hl l).2 R hR).1) R hR,
         (hKl' l).2.2.1 _ (fun R hR => ((hl l).2 R hR).2) R hR⟩⟩,
      fun l => ⟨(hOc l).1, (hOc l).2.1, (hOc l).2.2.1⟩, fun w hw => ?_, fun l => ⟨fun w hw => ?_,
        fun w hw hlg => (hOc l).2.2.2 _ ⟨w, hw, hlg, rfl⟩⟩⟩
    · have hL0 := (hlift w (Or.inl hw)).1
      exact hK0'.2.2.2 _ hL0 (hcen0 _ hL0 (hU0 w hw))
    · exact (hKl' l).2.2.2 _ (hlift w (Or.inr ⟨l, hw⟩)).1 (hcl l w hw)
end

end LogStepPreservation

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.towerInductionStep (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k) (hC : LogStepPreservation.CenterStepAtEveryLevel k p κ red sb tb φ) (hL : LogStepPreservation.LeafStepAtEveryLevel k p κ red sb tb φ) (hE : LogStepPreservation.EqualisationAtEveryLevel k p κ red sb tb φ)
    (hK : LogStepPreservation.PreservedByLogStepAtEveryLevel k p κ red sb tb φ) : RadiusTorsorTower.TowerStepExists k p κ red sb tb φ := by
  intro hB K _ _ _ O _ _ _ V B T hG hGV hBO i n I ψn ψd Dn Dd U₀ U r₀ D M lift d₀ d x x' hI hψn hψd hDn hDd hctx hx
    hinv
  exact LogStepPreservation.exists_step_preserving_invariant D V (hC hB K O V B T hG hGV hBO i r₀ D I hI)
    (hL hB K O V B T hG hGV hBO i r₀ D I ψn ψd Dn Dd hI hψn hψd hDn hDd) (hE hB K O V B T hG hGV hBO i r₀ D)
    (hK hB K O V B T hG hGV hBO i r₀ D I hI) hctx hx hinv

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
