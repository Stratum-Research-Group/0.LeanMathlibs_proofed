import Mathlib
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Desingularization.SingleBlowup.BlowupResolutions

def IsSimpleNormalCrossingsAt (X : Scheme.{u}) (D : Set X) (x : X) : Prop :=
  ∃ (_ : IsRegularLocalRing (X.presheaf.stalk x)) (m : ℕ) (z : Fin m → X.presheaf.stalk x)
    (S : Finset (Fin m)), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
    ringKrullDim (X.presheaf.stalk x) = m ∧
    ∀ (x' : X) (h : x' ⤳ x), x' ∉ D ↔ IsUnit (X.presheaf.stalkSpecializes h (∏ i ∈ S, z i))

end Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution
