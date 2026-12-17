import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllTowerRulesLocallyCanonical
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.allTowerRulesLocallyCanonical_of (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllLocallyCanonicalCharZero.{u}) (hp : ∀ (p : ℕ) [Fact p.Prime] (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonicalCharP p R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllTowerRulesLocallyCanonical.{u} := by
  intro j R V ξ hξ
  rcases CharP.char_is_prime_or_zero (V.X.residueField ξ) (ringChar (V.X.residueField ξ)) with hpr | h0'
  · have : Fact (ringChar (V.X.residueField ξ)).Prime := ⟨hpr⟩
    exact hp _ j R V ξ hξ (ringChar.charP _)
  · have : CharP (V.X.residueField ξ) 0 := h0' ▸ ringChar.charP _
    exact h0 j R V ξ hξ (CharP.charP_to_charZero _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllTowerRulesLocallyCanonical
