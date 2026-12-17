import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SubstitutionInverseConstruction
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesInverse

theorem exists_subst_inverse {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTaylorFactorization : TaylorFactorization k p) : ValuationInvariant k p := by
  intro K P _ _ _ _ _ η n n' j T hBig hO M h A hW E g hg
  obtain ⟨tay', hc, -, hle, hfac⟩ := hTaylorFactorization K P η n n' j T hBig
  obtain ⟨B, hB, hBA⟩ := exists_leftInverse T h A hW
  have hgs : IsIsoOver (Set.range fun h => E.i (η h)) g.symm := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [← hg.1 (g.symm x)]; simp
    · rw [AlgEquiv.symm_apply_eq]; exact (hg.2 x hx).symm
  set iR : P →+* E.Q := (E.i : P →+* E.Q) with hiR
  set gR : E.Q →+* E.Q := (g : E.Q →+* E.Q) with hgR
  have h1 : (A.map E.i)⁻¹ = B.map iR := inverse_map_eq hBA iR
  have h2 : (A.map fun x => g (E.i x))⁻¹ = B.map (gR.comp iR) := inverse_map_eq hBA (gR.comp iR)
  intro a l
  constructor
  · rw [h2, Matrix.mul_apply]
    have hm := exists_inverse T hO tay' hc hle hfac h A B hW hB hBA E g.symm hgs a l
    have : ∑ m, (A.map E.i) a m * (B.map (gR.comp iR)) m l =
        g (∑ m, g.symm (E.i (A a m)) * E.i (B m l)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      simp [Matrix.map_apply, hgR, hiR]
    rw [this, hg.1]; exact hm
  · rw [h1, Matrix.mul_apply]
    exact exists_inverse T hO tay' hc hle hfac h A B hW hB hBA E g hg a l

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
