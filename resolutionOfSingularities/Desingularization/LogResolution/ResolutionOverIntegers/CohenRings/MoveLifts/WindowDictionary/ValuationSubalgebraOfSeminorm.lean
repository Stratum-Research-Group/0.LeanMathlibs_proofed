import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GaussNormOfTorusPresentations
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.WordExpansion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open MvPowerSeries

universe u

namespace TorusGaussNorm

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def valuationSubalgebra (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) : Subalgebra k K where
  carrier := {x | x ∈ w.R ∧ w.v x ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    refine ⟨w.R.mul_mem ha hb, ?_⟩
    rw [w.mul a ha b hb]
    calc w.v a * w.v b ≤ 1 * 1 := mul_le_mul ha1 hb1 (w.nonneg b) zero_le_one
      _ = 1 := one_mul 1
  add_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    exact ⟨w.R.add_mem ha hb, (w.add a ha b hb).trans (max_le ha1 hb1)⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem isUnitIn_valuationSubalgebra_of_eq_one (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) {x : K} (hx : x ∈ w.R) (h1 : w.v x = 1) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn (valuationSubalgebra w) x := by
  have hne : w.v x ≠ 0 := by rw [h1]; exact one_ne_zero
  have hu : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn w.R x := by
    by_contra h
    exact hne ((w.supp x hx).2 h)
  have hinv : w.v x⁻¹ = 1 := by
    have key := w.mul x hx x⁻¹ hu.2.2
    rw [mul_inv_cancel₀ hu.2.1, w.one, h1, one_mul] at key
    exact key.symm
  exact ⟨⟨hx, h1.le⟩, hu.2.1, ⟨hu.2.2, hinv.le⟩⟩

theorem toFun_lt_one_of_not_isUnitIn (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) {x : K} (hx : x ∈ valuationSubalgebra w) (h : ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn (valuationSubalgebra w) x) :
    w.v x < 1 := by
  rcases lt_or_eq_of_le hx.2 with h' | h'
  · exact h'
  · exact absurd (isUnitIn_valuationSubalgebra_of_eq_one w hx.1 h') h

theorem isLocalSubalgebra_valuationSubalgebra (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra (valuationSubalgebra w) := by
  intro x hx
  by_cases h : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn (valuationSubalgebra w) x
  · exact Or.inl h
  · right
    have hlt := toFun_lt_one_of_not_isUnitIn w hx h
    have h1R : (1 - x) ∈ w.R := w.R.sub_mem w.R.one_mem hx.1
    have hge : 1 ≤ w.v (1 - x) := by
      have key := w.add (1 - x) h1R x hx.1
      rw [sub_add_cancel, w.one] at key
      rcases le_max_iff.1 key with h2 | h2
      · exact h2
      · exact absurd h2 (not_le.2 hlt)
    have hle : w.v (1 - x) ≤ 1 := ((valuationSubalgebra w).sub_mem (valuationSubalgebra w).one_mem hx).2
    exact isUnitIn_valuationSubalgebra_of_eq_one w h1R (le_antisymm hle hge)

theorem hasCenter_of_dominates_valuationSubalgebra (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) {R₁ : Subalgebra k K} (hd : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates (valuationSubalgebra w) R₁) :
    w.HasCenterOn R₁ := by
  refine ⟨fun x hx => (hd.1 hx).1, fun f hf => ⟨(hd.1 hf).2, ?_⟩⟩
  constructor
  · intro hlt hu
    have hfi : f⁻¹ ∈ valuationSubalgebra w := hd.1 hu.2.2
    have key := w.mul f (hd.1 hf).1 f⁻¹ hfi.1
    rw [mul_inv_cancel₀ hu.2.1, w.one] at key
    have h2 : w.v f * w.v f⁻¹ < 1 := by
      calc w.v f * w.v f⁻¹ ≤ w.v f * 1 := mul_le_mul_of_nonneg_left hfi.2 (w.nonneg f)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  · intro hn
    have hmem : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn (valuationSubalgebra w) := hd.2 ⟨hf, hn⟩
    exact toFun_lt_one_of_not_isUnitIn w hmem.1 hmem.2

end

end TorusGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
