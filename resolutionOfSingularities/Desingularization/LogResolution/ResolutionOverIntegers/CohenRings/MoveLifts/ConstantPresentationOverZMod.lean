import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.PBasisCoordinates
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PBasisExamples

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

section

variable (p : ℕ) [hp : Fact p.Prime]

theorem isPBasisRing_empty_of_pow_eq_self {A : Type*} [CommRing A] (h : ∀ x : A, x ^ p = x) (t : Fin 0 → A) : IsPBasisOfRing p t := by
  intro a
  refine ⟨fun _ => a, ?_, ?_⟩
  · simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, h]
  · intro c hc
    funext α
    have h1 : a = c α ^ p := by
      rw [hc]; simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, Subsingleton.elim _ α]
    rw [h1, h]

theorem isPBasisRing_zmod_empty (t : Fin 0 → ZMod p) : IsPBasisOfRing p t := isPBasisRing_empty_of_pow_eq_self p (fun x => ZMod.pow_card x) t

theorem ringExpChar_zmod : ringExpChar (ZMod p) = p := ringExpChar.eq (ZMod p) p

instance instFrobeniusFiniteZMod : Desingularization.LogResolution.FrobeniusFinite (ZMod p) :=
  ⟨by
    exact RingHom.Finite.of_surjective _ (fun x => ⟨x, by rw [frobenius_def, ringExpChar_zmod, ZMod.pow_card]⟩)⟩

instance instFFiniteCharPosZMod : Desingularization.LogResolution.FFiniteCharPos (ZMod p) := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite (ZMod p) p

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PBasisExamples
