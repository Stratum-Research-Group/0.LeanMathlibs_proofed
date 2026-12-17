import Foliation.AllRanks.Global.PrincipalizationRule.PrincipalizationOfTwoClauses
import Foliation.AllRanks.Global.PrincipalizationRule.EffectiveCartierPullback
import Foliation.AllRanks.Global.PrincipalizationRule.FiniteSubsetsInAffines

open AlgebraicGeometry CategoryTheory Hironaka

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

theorem kollarPrincipalizationRule_isEffectiveCartier (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap (kollarPrincipalizationRule k X p I hI).seq.topMap) := by
  have := kollarPrincipalizationRule_isReduced_top k X p I hI
  exact isEffectiveCartier_comap_of_dense _ I hI (kollarPrincipalizationRule_dense k X p I hI)

theorem kollarPrincipalizationRule_isPrincipalization : ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I), (kollarPrincipalizationRule k X p I hI).IsPrincipalization I := by
  intro k _ _ X p _ _ _ I hI
  have := isNoetherian_of_locallyOfFiniteType_quasiCompact p
  exact kollarPrincipalizationRule_isPrincipalization_of_parts k X p I hI (kollarPrincipalizationRule_isEffectiveCartier k X p I hI)
    (finiteSubsetsInAffines_of_isLocallyNoetherian (kollarPrincipalizationRule k X p I hI).seq)

end Foliation.AllRanks.Global.PrincipalizationRule
