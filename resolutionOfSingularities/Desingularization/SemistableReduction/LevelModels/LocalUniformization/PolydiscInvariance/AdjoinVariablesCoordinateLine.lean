import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordIndexAppendBoundary
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem adjoinVariablesPreservesCoordinateLine : AdjoinVariablesPreservesCoordinateLine vk := by
  intro K K' _ _ _ _ η η' C C' i s v hr hs hc hd hV hx hx' hy hW l α α' hα hE
  have hmap : ∀ f, α' (i f) = MvPowerSeries.map (i : K →+* K') (α f) := by
    intro f
    refine MvPowerSeries.ext fun d => ?_
    rw [hE.1, coeff_map]
    rfl
  have ht : ∀ l0, C'.coord (coordIndexAppendBoundary hr hs hc hd l0) = i (C.coord l0) := by
    rintro (a | a | a | a)
    · show C'.x _ = _
      rw [hx]; simp [FramedSemistableRing.coord]
    · show C'.y _ = _
      rw [hy]; simp [FramedSemistableRing.coord]
    · show C'.W _ = _
      rw [hW]; simp [FramedSemistableRing.coord]
    · show C'.x' _ = _
      rw [hx']; simp [FramedSemistableRing.coord]
  have he : ∀ l0, C'.isMultiplicative (coordIndexAppendBoundary hr hs hc hd l0) = C.isMultiplicative l0 := by
    rintro (a | a | a | a) <;> rfl
  have hprod : ∏ a, C'.x a ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => C'.x_ne a
  have hx0 : C'.complementaryCoord * ∏ a, C'.x a = algebraMap k K' C'.ϖ := by
    unfold FramedSemistableRing.complementaryCoord
    exact div_mul_cancel₀ _ hprod
  refine ⟨ExtensionFixing.isDeformationMap_of_isExtensionFixing hV hα.1 hE, ?_, fun j => ?_⟩
  · rw [← map_prod α', ← map_mul, hx0, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  rcases exists_eq_coordIndexAppendBoundary_or_natAdd hr hs hc hd j with ⟨l0, rfl⟩ | ⟨b, rfl⟩
  · rw [ht, hmap, hα.2.2 l0, he]
    by_cases h : l0 = l
    · subst h
      rw [if_pos rfl, if_pos rfl]
      split_ifs <;> simp [map_mul, map_add]
    · have h' : coordIndexAppendBoundary hr hs hc hd l0 ≠ coordIndexAppendBoundary hr hs hc hd l :=
        fun e => h (coordIndexAppendBoundary_injective hr hs hc hd e)
      rw [if_neg h, if_neg h']
      simp
  · have hb : C'.coord (Sum.inr (Sum.inr (Sum.inr (Fin.cast hs.symm (Fin.natAdd C.s b))))) = v b := by
      show C'.x' _ = _
      rw [hx']; simp
    rw [hb, hE.2 b, if_neg (natAdd_ne_coordIndexAppendBoundary hr hs hc hd b l)]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
