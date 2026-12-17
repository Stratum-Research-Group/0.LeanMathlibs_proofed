import Mathlib
import Foliation.Compat.Blowups.BlowupIsoOffCenter
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Derivations.IdealSheafOrder
import ResolutionCharZero.Derivations.OrderComap
import ResolutionCharZero.MaximalContact.Tuning
import ResolutionCharZero.Principalization.MarkedOrderReduction.ResidualOrderBound
import ResolutionCharZero.Principalization.Monomial.MonomialKey
import ResolutionCharZero.Principalization.OrderReduction.CoSupportStep
import ResolutionCharZero.Principalization.OrderReduction.MaxContactBody
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Hironaka

theorem monomial_orderAt_comap_of_notMem_exceptional
    (T : MarkedTriple.{u}) (_hT : T.Valid) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z)
    (x' : X') (hx' : x' ∉ (Desingularization.Blowup.exceptionalIdeal π Z).support)
    (A : T.scheme.IdealSheafData) :
    orderAt (A.comap π) x' = orderAt A (π.base x') := by
  have hx : π.base x' ∉ Z.support := by
    intro hc
    apply hx'
    rw [Desingularization.Blowup.exceptionalIdeal_eq_comap]
    exact Scheme.IdealSheafData.mem_support_comap.mpr hc
  have : IsIso (π.stalkMap x') := isIso_stalkMap_of_isBlowup π Z hπ x' hx
  exact orderAt_comap_of_isIso_stalkMap π A x'

end Hironaka
