import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.IndependentReduction
import Desingularization.LogResolution.OrthonormalFrames.TaylorMapsCompatibility
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem blockNormEqHullNorm_of_blockNormEqFlagHullNorm {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : QuotientKind) (hKj : BlockNormEqFlagHullNorm k p κ) (hRF : RestrictionIsometricRingHom k p) : BlockNormEqHullNorm k p κ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hnorm hF hsj Y hsF heF hkap E S' hBC r c h'
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have htj := (taylorMapsCompatible_of_perfectBaseField (k := k) (p := p) κ K P v G η n t s e' j hj hnorm hF hsj Y hsF heF
    hkap).2.1
  obtain ⟨hK1, hK2, -⟩ := hKj K P v G η n t s e' j hj hnorm hF hsj Y hsF heF hkap E S' hBC
  obtain ⟨hR1, hR2, hFiberNormCond, -⟩ := hRF K P η n 0 j (n - j) Y.T
  obtain ⟨y', hy, hind⟩ := HullTensorLift.exists_supNorm_le_one_algebraicIndependent_reduction Y E S' hBC hK1 hK2 (fun x y => (hR1 x y).1)
    (fun x y => (hR1 x y).2) (fun x => (hR2 x).2.2) hFiberNormCond
  have hM : ∀ s, (h' s : K) ∈ Y.S.M := fun s => by rw [← hBC.1]; exact (h' s).2
  set h : Fin r → Y.S.M := fun s => ⟨h' s, hM s⟩
  have key := HullTensorLift.supNorm_eq_of_algebraicIndependent_reduction E.big.onto (HullTensorLift.tensorLiftThroughLevelHull Y E) (HullTensorLift.tensorLiftThroughFieldHull Y E)
    (fun x => (HullTensorLift.supNorm_tensorLiftThroughFieldHull_le Y htj E S' hBC hK1 x).1)
    (fun x => (HullTensorLift.supNorm_tensorLiftThroughFieldHull_le Y htj E S' hBC hK1 x).2.1)
    (fun x => (HullTensorLift.supNorm_tensorLiftThroughFieldHull_le Y htj E S' hBC hK1 x).2.2) y' hy hind (∑ s, c s ⊗ₜ[k] h s)
  rw [HullTensorLift.tensorLiftThroughLevelHull_sum_tmul, HullTensorLift.tensorLiftThroughFieldHull_sum_tmul] at key
  rw [hK1 r c h h' (fun s => rfl), key]

end Desingularization.LogResolution.DeckTransformations
