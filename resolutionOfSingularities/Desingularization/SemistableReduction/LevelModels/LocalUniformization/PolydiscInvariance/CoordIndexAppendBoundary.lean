import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgebraicIndependentSnoc
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.UniquenessOfDeformationMaps
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

theorem coordIndexAppendBoundary_injective {r c d s r' c' d' s' e : ℕ} (hr : r' = r) (hs : s' = s + e) (hc : c' = c) (hd : d' = d) :
    Function.Injective (coordIndexAppendBoundary hr hs hc hd) := by
  refine Sum.map_injective.2 ⟨Fin.cast_injective _, Sum.map_injective.2 ⟨Fin.cast_injective _,
    Sum.map_injective.2 ⟨Fin.cast_injective _, fun a b h => ?_⟩⟩⟩
  exact Fin.castAdd_injective _ _ (Fin.cast_injective _ h)

theorem exists_eq_coordIndexAppendBoundary_or_natAdd {r c d s r' c' d' s' e : ℕ} (hr : r' = r) (hs : s' = s + e) (hc : c' = c) (hd : d' = d)
    (j : Fin r' ⊕ Fin c' ⊕ Fin d' ⊕ Fin s') :
    (∃ l, j = coordIndexAppendBoundary hr hs hc hd l) ∨
      ∃ b : Fin e, j = Sum.inr (Sum.inr (Sum.inr (Fin.cast hs.symm (Fin.natAdd s b)))) := by
  rcases j with a | a | a | a
  · exact Or.inl ⟨Sum.inl (Fin.cast hr a), by simp [coordIndexAppendBoundary]⟩
  · exact Or.inl ⟨Sum.inr (Sum.inl (Fin.cast hc a)), by simp [coordIndexAppendBoundary]⟩
  · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inl (Fin.cast hd a))), by simp [coordIndexAppendBoundary]⟩
  · obtain ⟨t, rfl⟩ : ∃ t : Fin (s + e), a = Fin.cast hs.symm t := ⟨Fin.cast hs a, by simp⟩
    induction t using Fin.addCases with
    | left b => exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inr b)), rfl⟩
    | right b => exact Or.inr ⟨b, rfl⟩

theorem natAdd_ne_coordIndexAppendBoundary {r c d s r' c' d' s' e : ℕ} (hr : r' = r) (hs : s' = s + e) (hc : c' = c) (hd : d' = d) (b : Fin e)
    (l : Fin r ⊕ Fin c ⊕ Fin d ⊕ Fin s) :
    (Sum.inr (Sum.inr (Sum.inr (Fin.cast hs.symm (Fin.natAdd s b)))) : Fin r' ⊕ Fin c' ⊕ Fin d' ⊕ Fin s') ≠
      coordIndexAppendBoundary hr hs hc hd l := by
  rcases l with a | a | a | a
  · simp [coordIndexAppendBoundary]
  · simp [coordIndexAppendBoundary]
  · simp [coordIndexAppendBoundary]
  · intro h
    have h1 : Fin.natAdd s b = Fin.castAdd e a :=
      Fin.cast_injective _ (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
    have h2 := congrArg Fin.val h1
    simp at h2
    omega

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
