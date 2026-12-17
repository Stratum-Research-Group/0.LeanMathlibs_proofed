import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockInverse
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FiberTaylor

theorem blockField_of_chartTargetRing {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : ExtensionKind) (hT : chartTargetRing k p κ) : blockField k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hη hF hs Y
  obtain ⟨-, hΦ, hOnly, -⟩ := hT K P v η n t s j hj hη hF hs Y
  intro E S' hBC
  have hmem : ∀ h' : S'.M, ((h' : K)) ∈ Y.S.M := fun h' => hBC.1 ▸ h'.2
  have hΦx : ∀ h : Y.S.M, η h ∈ Y.KKj := fun h => (hΦ h).1
  refine ⟨?_, ?_, ?_⟩
  · intro r c h h' hh
    rw [block_eq Y E S' hBC c h' h (fun s => hh s),
      hull_map_equiv Y (E.i : P →+* E.Q) (fun x => E.iso x)]
  · intro r c h' hc
    obtain ⟨hh, hhd⟩ : ∃ hh : Fin r → Y.S.M, ∀ s, ((h' s : S'.M) : K) = hh s :=
      ⟨fun s => ⟨h' s, hmem _⟩, fun s => rfl⟩
    rw [block_eq Y E S' hBC _ h' hh hhd]
    have hx : ∑ s, c s * ((⟨η (hh s), hΦx _⟩ : Y.KKj) : P) ∈ Y.KKj :=
      sum_mem fun s _ => mul_mem (Y.Kj_le (hc s)) (hΦx _)
    have e1 : ∑ s, E.i (c s) • map (E.i : P →+* E.Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (hh s))) =
        map (E.i : P →+* E.Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.tayj ⟨_, hx⟩)) := by
      rw [fiber_taylor_linear Y hOnly c hc (fun s => ⟨η (hh s), hΦx _⟩) hx, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul_of_ringHom, (hΦ _).2]
      rfl
    rw [e1, supNorm_map (E.i : P →+* E.Q) (fun x => E.iso x), (supNorm_fiber_taylor Y _).2]
    simp only [hhd]
  · intro γ hγ r c h'
    exact block_inv Y hΦ hOnly E S' hBC γ hγ c h'

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
