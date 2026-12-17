import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.TensorLiftReduction
import Desingularization.SemistableReduction.InitialFrames.LevelTaylorMap
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem fiberNormEqHullSupNorm_of_fiberNormAtOrigin {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : DiscQuotientKind) (hKj : FiberCombinationSupNormEqLevelHullNorm k p κ) (hRF : RestrictionIsometric k p) : FiberCombinationSupNormEqHullSupNorm k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y E S' hBC r c h'
  classical
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have htj := (levelTaylorMapProperties (k := k) (p := p) κ K P v η n t s j hj hv hfr hsj Y).2.1
  obtain ⟨hK1, hK2, -⟩ := hKj K P v η n t s j hj hv hfr hsj Y E S' hBC
  obtain ⟨hR1, hR2, hFiberNormCond, -⟩ := hRF K P η n 0 j (n - j) Y.T hfr.vff.1
  obtain ⟨y', hy, hind⟩ := TensorLiftHulls.exists_algebraicIndependent_reduction_tensorLift Y E S' hBC hK1 hK2 (fun x y => (hR1 x y).1)
    (fun x y => (hR1 x y).2) (fun x => (hR2 x).2.2) hFiberNormCond
  have hM : ∀ s, (h' s : K) ∈ Y.S.M := fun s => by rw [← hBC.1]; exact (h' s).2
  set h : Fin r → Y.S.M := fun s => ⟨h' s, hM s⟩
  have key := TensorLiftHulls.supN_eq_of_algebraicIndependent_reduction E.big.onto (TensorLiftHulls.tensorLiftLevelHull Y E) (TensorLiftHulls.tensorLiftFullHull Y E)
    (fun x => (TensorLiftHulls.isRestr_levelHull_and_supN_fullHull_le Y htj E S' hBC hK1 x).1)
    (fun x => (TensorLiftHulls.isRestr_levelHull_and_supN_fullHull_le Y htj E S' hBC hK1 x).2.1)
    (fun x => (TensorLiftHulls.isRestr_levelHull_and_supN_fullHull_le Y htj E S' hBC hK1 x).2.2) y' hy hind (∑ s, c s ⊗ₜ[k] h s)
  rw [TensorLiftHulls.tensorLiftLevelHull_sum_tmul, TensorLiftHulls.tensorLiftFullHull_sum_tmul] at key
  rw [hK1 r c h h' (fun s => rfl), key]

end Desingularization.SemistableReduction.AffinoidFrames
