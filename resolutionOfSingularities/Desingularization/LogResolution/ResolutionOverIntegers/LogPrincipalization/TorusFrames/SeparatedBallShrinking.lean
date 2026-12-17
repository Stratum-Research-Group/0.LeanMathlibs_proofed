import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BallShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DerivationCriterionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.BallMembership
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.BlowupModelSeparated
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace NormalizedBlowupSeparated
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isSeparatedSpace_normalizedBlowup {W : PointSpace k K} (hW : SeparatedSpaceBall.IsSeparatedSpace W) (J : IdealSheaf k K) : SeparatedSpaceBall.IsSeparatedSpace (normalizedBlowup W J) := by
  intro R1 h1 R2 h2 O hO d1 d2
  obtain ⟨R01, hR01, j1, hj1, h10, A1, rfl, hs1, e1⟩ := h1
  obtain ⟨R02, hR02, j2, hj2, h20, A2, rfl, hs2, e2⟩ := h2
  have h : R01 = R02 := hW R01 hR01 R02 hR02 O hO ⟨e1.1.trans d1.1, e1.2.trans d1.2⟩
    ⟨e2.1.trans d2.1, e2.2.trans d2.2⟩
  subst h
  exact le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.InverseOfDominating.le_of_dominates_of_mem_spec_adjoin_div hj2 hj1 h20 h10 hs2 hs1 d2 d1)
    (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.InverseOfDominating.le_of_dominates_of_mem_spec_adjoin_div hj1 hj2 h10 h20 hs1 hs2 d1 d2)

theorem isSeparatedSpace_of_isOpenSubspace_normalizedBlowup {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V V' : PointSpace k K} {I : IdealSheaf k K} (hM : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W)
    (hO : IsOpenSubspace V' (normalizedBlowup V I)) : SeparatedSpaceBall.IsSeparatedSpace V' := by
  obtain ⟨W, hW, hVW⟩ := hM
  have hV : SeparatedSpaceBall.IsSeparatedSpace V := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.BallMembership.isSeparatedSpace_of_isOpenSubspace hW hVW
  exact fun R hR R' hR' O hO' d d' => isSeparatedSpace_normalizedBlowup hV I R (hO.1 hR) R' (hO.1 hR') O hO' d d'

end NormalizedBlowupSeparated

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
