import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.FiberNormAtOriginIsometry
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.FiberRestriction

theorem fiberNormAtOriginEqLevelNorm_of_levelTaylorMapProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : DiscQuotientKind) (hT : LevelTaylorMapProperties k p κ) : FiberCombinationSupNormEqLevelHullNorm k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hη hF hs Y
  obtain ⟨-, hΦ, hOnly, -⟩ := hT K P v η n t s j hj hη hF hs Y
  intro E S' hBC
  have hmem : ∀ h' : S'.M, ((h' : K)) ∈ Y.S.M := fun h' => hBC.1 ▸ h'.2
  have hΦx : ∀ h : Y.S.M, η h ∈ Y.KKj := fun h => (hΦ h).1
  refine ⟨?_, ?_, ?_⟩
  · intro r c h h' hh
    rw [fiberNorm_zero_eq_supNorm_sum_map_restrictFiber Y E S' hBC c h' h (fun s => hh s),
      supNorm_sum_hull_eq_supNorm_sum_restrictFiber Y (E.i : P →+* E.Q) (fun x => E.iso x)]
  · intro r c h' hc
    obtain ⟨hh, hhd⟩ : ∃ hh : Fin r → Y.S.M, ∀ s, ((h' s : S'.M) : K) = hh s :=
      ⟨fun s => ⟨h' s, hmem _⟩, fun s => rfl⟩
    rw [fiberNorm_zero_eq_supNorm_sum_map_restrictFiber Y E S' hBC _ h' hh hhd]
    have hx : ∑ s, c s * ((⟨η (hh s), hΦx _⟩ : Y.KKj) : P) ∈ Y.KKj :=
      sum_mem fun s _ => mul_mem (Y.Kj_le (hc s)) (hΦx _)
    have e1 : ∑ s, E.i (c s) • map (E.i : P →+* E.Q) (restrictToFrameVariables (j := j) (Y.S.Φ (hh s))) =
        map (E.i : P →+* E.Q) (restrictToFrameVariables (j := j) (Y.tayj ⟨_, hx⟩)) := by
      rw [restrictFiber_taylorCompleted_sum Y hOnly c hc (fun s => ⟨η (hh s), hΦx _⟩) hx, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Desingularization.SemistableReduction.AffinoidFrames.FiberRestriction.map_smul, (hΦ _).2]
      rfl
    rw [e1, supN_map (E.i : P →+* E.Q) (fun x => E.iso x), (supNorm_restrictFiber_taylorCompleted Y _).2]
    simp only [hhd]
  · intro γ hγ r c h'
    exact fiberNorm_zero_map_isometry Y hΦ hOnly E S' hBC γ hγ c h'

end Desingularization.SemistableReduction.AffinoidFrames
