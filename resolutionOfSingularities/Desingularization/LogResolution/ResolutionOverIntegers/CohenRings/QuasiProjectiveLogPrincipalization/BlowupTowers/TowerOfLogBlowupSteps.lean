import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerTopIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace LogBlowupTower
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {om : UntiltPointRel Vp Λ K tb} {eqv : PointSpace Λ K → Prop}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.IsTowerOfLogBlowupSteps (V V' : ℕ → PointSpace Λ K) (I J mm : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ) (T I₀ : IdealSheaf Λ K) (L : ℕ) : Prop :=
  ∀ i < L, IsTowerLevel F om (V i) (V' i) (pullback (V 0) T) (pullback (V 0) I₀) (I i) (J i) (D i) ∧
      LogBlowupTower.IsRegularSncLogBlowupStep F (V' i) (V (i + 1)) (mm i) ∧ ∀ R ∈ V (i + 1), IsPrincipalAt (pullback (V i) (J i)) R

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.exists_dominated_of_mem_intermediate {V V' : ℕ → PointSpace Λ K} {I J mm : ℕ → IdealSheaf Λ K} {D : ℕ → ℕ} {T I₀ : IdealSheaf Λ K} {L : ℕ}
    (hT : IsTowerOfLogBlowupSteps F (om := om) V V' I J mm D T I₀ L) : ∀ i < L, ∀ R ∈ V' i, ∃ R₀ ∈ V i, Dominates R R₀ := by
  intro i hi R hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := (hT i hi).1.2.1.1 hR
  exact ⟨R₀, hR₀, hd⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.exists_dominated_intermediate_of_mem_succ {V V' : ℕ → PointSpace Λ K} {I J mm : ℕ → IdealSheaf Λ K} {D : ℕ → ℕ} {T I₀ : IdealSheaf Λ K} {L : ℕ}
    (hT : IsTowerOfLogBlowupSteps F (om := om) V V' I J mm D T I₀ L) : ∀ i < L, ∀ R ∈ V (i + 1), ∃ R₀ ∈ V' i, Dominates R R₀ := by
  intro i hi R hR
  have hR' : R ∈ normalizedBlowup (V' i) (mm i) := (hT i hi).2.1.1.2.2.2 ▸ hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR'
  exact ⟨R₀, hR₀, hd⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.exists_dominated_of_mem_succ {V V' : ℕ → PointSpace Λ K} {I J mm : ℕ → IdealSheaf Λ K} {D : ℕ → ℕ} {T I₀ : IdealSheaf Λ K} {L : ℕ}
    (hT : IsTowerOfLogBlowupSteps F (om := om) V V' I J mm D T I₀ L) : ∀ i < L, ∀ R ∈ V (i + 1), ∃ R₀ ∈ V i, Dominates R R₀ := by
  intro i hi R hR
  obtain ⟨R', hR', hd'⟩ := exists_dominated_intermediate_of_mem_succ F hT i hi R hR
  obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominated_of_mem_intermediate F hT i hi R' hR'
  exact ⟨R₀, hR₀, NormalAffineChart.dominates_trans hd' hd₀⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.windowHypotheses_pullback_of_isTowerOfLogBlowupSteps (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hNV : NormalizedBlowupIsVariety Λ) (h1 : RadiusHypothesisPersists F om eqv)
    (hAC : MonicPolynomialsHaveRoots Vp) (hEK : EquivarianceIsPreserved F om eqv) {V V' : ℕ → PointSpace Λ K} {I J mm : ℕ → IdealSheaf Λ K} {D : ℕ → ℕ}
    {T I₀ : IdealSheaf Λ K} {r₀ L : ℕ} (hw0 : WindowHypotheses (p := p) F eqv (V 0) T r₀) (hT : IsTowerOfLogBlowupSteps F (om := om) V V' I J mm D T I₀ L)
    (hne : ∀ i ≤ L, (V i).Nonempty) : ∀ i ≤ L, WindowHypotheses (p := p) F eqv (V i) (pullback (V 0) T) r₀ := by
  have hst := exists_dominated_of_mem_succ F hT
  have hov := WindowHypotheses.liesOver_zero hst
  have hV0 : IsNormalVariety (V 0) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 (hne 0 (Nat.zero_le _))
  have hTidl : IsCoherentIdeal (V 0) T := hw0.2.2.2.2.2.1.1
  intro i
  induction i with
  | zero => intro _; exact WindowHypotheses.windowHypotheses_congr F (fun R hR => (hI.pull_self hV0 hTidl hR).symm) hw0
  | succ i ih =>
    intro hi
    have hwi := ih (by omega)
    have hVi : IsNormalVariety (V i) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hwi (hne i (by omega))
    have hts := (hT i (by omega)).1
    have hw' := WindowHypotheses.windowHypotheses_congr F (fun R hR => hI.pull_pull hV0 hVi (hov i (by omega))
        (WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hts.2.1 hR) (exists_dominated_of_mem_intermediate F hT i (by omega) R hR))
      (h1 hAC hEK (V i) (V' i) (pullback (V 0) T) (I i) r₀ hwi (Or.inl ⟨hts.1, hts.2.1⟩) hts.2.2.1 hts.2.2.2.1)
    have hV'ne : (V' i).Nonempty := by
      obtain ⟨R, hR⟩ := hne (i + 1) hi
      obtain ⟨R', hR', -⟩ := exists_dominated_intermediate_of_mem_succ F hT i (by omega) R hR
      exact ⟨R', hR'⟩
    have hV'var : IsNormalVariety (V' i) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw' hV'ne
    obtain ⟨⟨hmI, hmInv, hmMono, hmeq⟩, hsnc⟩ := (hT i (by omega)).2.1
    have hinv : F.G.IsCoveredByHomogeneousCharts (V (i + 1)) := by
      rw [hmeq]; exact (hNV K j F (V' i) (mm i) hV'var hts.2.2.1 hmI hmInv).2.1
    have hov' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (V' i) (V 0) := by
      intro R hR
      obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominated_of_mem_intermediate F hT i (by omega) R hR
      obtain ⟨R₀, hR₀, hd₀⟩ := hov i (by omega) R₁ hR₁
      exact ⟨R₀, hR₀, NormalAffineChart.dominates_trans hd₁ hd₀⟩
    have h2 := h1 hAC hEK (V' i) (V (i + 1)) (pullback (V 0) T) (mm i) r₀ hw'
      (Or.inr ⟨mm i, hmI, hmInv, hmMono, hmeq⟩) hinv hsnc
    obtain ⟨Wm, -, hVW⟩ := h2.1
    exact WindowHypotheses.windowHypotheses_congr F (fun R hR => hI.pull_pull hV0 hV'var hov' (WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hVW hR)
      (exists_dominated_intermediate_of_mem_succ F hT i (by omega) R hR)) h2

end
end LogBlowupTower
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
