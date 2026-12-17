import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.BaseSeriesIsometry
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.InverseSeries

theorem flagInvariantUnderIso_of_taylorFactorsThroughSubst {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTaylorFactors : TaylorFactorsThroughSubst k p) : FlagInvariantUnderIso k p := by
  intro K P _ _ _ _ _ η n n' j T hBig hO M h A hW E g hg
  obtain ⟨tay', hc, -, hle, hfac⟩ := hTaylorFactors K P η n n' j T hBig
  obtain ⟨B, hB, hBA⟩ := exists_mul_eq_one_of_isOrthonormalFlagBasis T h A hW
  have hgs : IsIsometryFixing (Set.range fun h => E.i (η h)) g.symm := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [← hg.1 (g.symm x)]; simp
    · rw [AlgEquiv.symm_apply_eq]; exact (hg.2 x hx).symm
  set iR : P →+* E.Q := (E.i : P →+* E.Q) with hiR
  set gR : E.Q →+* E.Q := (g : E.Q →+* E.Q) with hgR
  have h1 : (A.map E.i)⁻¹ = B.map iR := inv_map_eq_map_of_mul_eq_one hBA iR
  have h2 : (A.map fun x => g (E.i x))⁻¹ = B.map (gR.comp iR) := inv_map_eq_map_of_mul_eq_one hBA (gR.comp iR)
  intro a l
  constructor
  · rw [h2, Matrix.mul_apply]
    have hm := norm_sum_isometry_embedding_mul_le_one T hO tay' hc hle hfac h A B hW hB hBA E g.symm hgs a l
    have hsum : ∑ m, (A.map E.i) a m * (B.map (gR.comp iR)) m l =
        g (∑ m, g.symm (E.i (A a m)) * E.i (B m l)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      simp [Matrix.map_apply, hgR, hiR]
    rw [hsum, hg.1]; exact hm
  · rw [h1, Matrix.mul_apply]
    exact norm_sum_isometry_embedding_mul_le_one T hO tay' hc hle hfac h A B hW hB hBA E g hg a l

end Desingularization.LogResolution.DeckTransformations
