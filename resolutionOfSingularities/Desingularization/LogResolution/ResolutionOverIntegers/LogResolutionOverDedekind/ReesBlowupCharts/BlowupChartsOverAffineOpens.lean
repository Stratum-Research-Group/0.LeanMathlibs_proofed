import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.LogResolution.ResolutionProblems.LogResolutionExistence.StrictLogResolutionWithCharts.BlowupCharts
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence

open Desingularization.Blowup

def ReesChartRingEquivBlowupChartSubalgebra : Prop :=
  ∀ (R : Type u) [CommRing R] (I : Ideal R) (m : ℕ) (g : Fin m → R), Ideal.span (Set.range g) = I →
    ∀ (i : Fin m) (hg : g i ∈ I),
      ∃ e : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I ⟨g i, hg⟩) ≃+*
          Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions.blowupChartSubalgebra g i,
        e.toRingHom.comp (Desingularization.Blowup.chartRingHom I ⟨g i, hg⟩) = algebraMap R (Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions.blowupChartSubalgebra g i)

def HasBlowupChartsOverAffineOpensOfIsBlowup : Prop :=
  ∀ (X W : Scheme.{u}) [IsLocallyNoetherian X] (π : W ⟶ X) (J : X.IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf π J → Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions.HasBlowupChartsOverAffineOpens π J

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence
