import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.BlockNormIsometry
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.FiberBlockNorm

theorem blockNormEqFlagHullNorm_of_taylorMapsCompatible {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : QuotientKind) (hT : TaylorMapsCompatible k p κ) : BlockNormEqFlagHullNorm k p κ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hs Y hsF heF hkap
  obtain ⟨-, hΦ, hOnly, -⟩ := hT K P v G η n t s e' j hj hη hF hs Y hsF heF hkap
  intro E S' hBC
  have hmem : ∀ h' : S'.M, ((h' : K)) ∈ Y.S.M := fun h' => hBC.1 ▸ h'.2
  have hΦx : ∀ h : Y.S.M, η h ∈ Y.KKj := fun h => (hΦ h).1
  refine ⟨?_, ?_, ?_⟩
  · intro r c h h' hh
    rw [blockNorm_eq_supNorm_sum_restrictToFiber Y E S' hBC c h' h (fun s => hh s),
      supNorm_sum_map_expansion_eq_restrictToFiber Y (E.i : P →+* E.Q) (fun x => E.iso x)]
  · intro r c h' hc
    obtain ⟨hh, hhd⟩ : ∃ hh : Fin r → Y.S.M, ∀ s, ((h' s : S'.M) : K) = hh s :=
      ⟨fun s => ⟨h' s, hmem _⟩, fun s => rfl⟩
    rw [blockNorm_eq_supNorm_sum_restrictToFiber Y E S' hBC _ h' hh hhd]
    have hx : ∑ s, c s * ((⟨η (hh s), hΦx _⟩ : Y.KKj) : P) ∈ Y.KKj :=
      sum_mem fun s _ => mul_mem (Y.Kj_le (hc s)) (hΦx _)
    have e1 : ∑ s, E.i (c s) • map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (hh s))) =
        map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.tayj ⟨_, hx⟩)) := by
      rw [restrictToFiber_taylorCompleted_sum Y hOnly c hc (fun s => ⟨η (hh s), hΦx _⟩) hx, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul_eq_smul_map, (hΦ _).2]
      rfl
    rw [e1, supNorm_map (E.i : P →+* E.Q) (fun x => E.iso x), (supNorm_restrictToFiber_taylorCompleted Y _).2]
    simp only [hhd]
  · intro γ hγ r c h'
    exact blockNorm_apply_isometry_eq Y hΦ hOnly E S' hBC γ hγ c h'

end Desingularization.LogResolution.DeckTransformations
