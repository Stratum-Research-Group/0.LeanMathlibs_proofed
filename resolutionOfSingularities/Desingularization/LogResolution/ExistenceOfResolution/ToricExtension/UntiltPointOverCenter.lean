import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.IntegerFractions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInSubmonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInSubmonoidSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPointsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPointOverCenter
section
open NNReal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsUntiltPointOver_of_isLocalization_int (k : Type u) [CommRing k] (M : Submonoid ℤ) [IsLocalization M k]
    (hPS : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
      (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsPointOfSeminorm V)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
      (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsUntiltPointOver k := by
  intro K _ _ _ p _ O _ _ _ V _ hAC hF1 j F _ w hw hwp
  obtain ⟨hwX, -, Rc, hRc, c⟩ := hw
  obtain ⟨t, h1, hfr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_finset_adjoin_int_fractions M F.var w hwX hRc c
  haveI : Algebra.FiniteType ℤ (Algebra.adjoin ℤ (t : Set K)) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset t)
  let w₀ : Algebra.adjoin ℤ (t : Set K) → ℝ≥0 := fun a => ⟨w.v a, w.nonneg a⟩
  have hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w₀ := by
    refine ⟨Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.toFun_zero w), Subtype.ext w.one,
      fun x y => Subtype.ext (w.mul _ (h1 x x.2).1 _ (h1 y y.2).1), fun x y => ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    exact w.add _ (h1 x x.2).1 _ (h1 y y.2).1
  have hle : ∀ x, w₀ x ≤ 1 := fun x => by
    rw [← NNReal.coe_le_coe]
    exact (h1 x x.2).2
  have hpl : w₀ (p : Algebra.adjoin ℤ (t : Set K)) < 1 := by
    rw [← NNReal.coe_lt_coe]
    show w.v ((p : Algebra.adjoin ℤ (t : Set K)) : K) < 1
    push_cast
    exact hwp
  obtain ⟨ξ, η₀, hξ, hn⟩ := hPS p O V hAC hF1 _ w₀ hs hle hpl
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_untiltPoint_liesOver M V (hC p O V) ξ hξ w _ (fun a ha => (h1 a ha).1) hfr η₀ (fun r => by rw [hn]; rfl)

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPointOverCenter
