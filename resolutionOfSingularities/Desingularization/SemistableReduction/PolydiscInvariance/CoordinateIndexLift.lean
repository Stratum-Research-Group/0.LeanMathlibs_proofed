import Desingularization.SemistableReduction.PolydiscInvariance.TranscendentalSnoc
import Desingularization.SemistableReduction.PolydiscInvariance.FixingExtensions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.VarsFactorThroughRatFunc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

theorem liftCoordinateIndex_injective {r c d r' c' d' s : ℕ} (hr : r' = r + s) (hc : c' = c) (hd : d' = d) :
    Function.Injective (liftCoordinateIndex hr hc hd) := by
  refine Sum.map_injective.2 ⟨fun a b h => ?_, Sum.map_injective.2 ⟨Fin.cast_injective _, Fin.cast_injective _⟩⟩
  exact Fin.castAdd_injective _ _ (Fin.cast_injective _ h)

theorem exists_liftCoordinateIndex_or_eq_natAdd {r c d r' c' d' s : ℕ} (hr : r' = r + s) (hc : c' = c) (hd : d' = d)
    (j : Fin r' ⊕ Fin c' ⊕ Fin d') :
    (∃ l, j = liftCoordinateIndex hr hc hd l) ∨ ∃ b : Fin s, j = Sum.inl (Fin.cast hr.symm (Fin.natAdd r b)) := by
  rcases j with a | a | a
  · obtain ⟨e, rfl⟩ : ∃ e : Fin (r + s), a = Fin.cast hr.symm e := ⟨Fin.cast hr a, by simp⟩
    induction e using Fin.addCases with
    | left b => exact Or.inl ⟨Sum.inl b, rfl⟩
    | right b => exact Or.inr ⟨b, rfl⟩
  · exact Or.inl ⟨Sum.inr (Sum.inl (Fin.cast hc a)), by simp [liftCoordinateIndex]⟩
  · exact Or.inl ⟨Sum.inr (Sum.inr (Fin.cast hd a)), by simp [liftCoordinateIndex]⟩

theorem natAdd_ne_liftCoordinateIndex {r c d r' c' d' s : ℕ} (hr : r' = r + s) (hc : c' = c) (hd : d' = d) (b : Fin s)
    (l : Fin r ⊕ Fin c ⊕ Fin d) :
    (Sum.inl (Fin.cast hr.symm (Fin.natAdd r b)) : Fin r' ⊕ Fin c' ⊕ Fin d') ≠ liftCoordinateIndex hr hc hd l := by
  rcases l with a | a | a
  · intro h
    have h1 : Fin.natAdd r b = Fin.castAdd s a := Fin.cast_injective _ (Sum.inl_injective h)
    have h2 := congrArg Fin.val h1
    simp at h2
    omega
  · simp [liftCoordinateIndex]
  · simp [liftCoordinateIndex]

end Desingularization.SemistableReduction.CubeTranslations.VarsFactorThroughRatFunc
