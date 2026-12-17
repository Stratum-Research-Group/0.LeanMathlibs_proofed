import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

def IsIntegralOverIdeal {A : Type u} [CommRing A] (I : Ideal A) (x : A) : Prop :=
  ∃ n : ℕ, ∃ c : ℕ → A, (∀ i, c i ∈ I ^ i) ∧ x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i = 0

end Desingularization.FunctorialResolution.IntegralClosurePowers
