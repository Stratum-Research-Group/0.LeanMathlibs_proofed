import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PrimeSpanOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackMonotonicity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdealMonotonicity
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdealMonotonicity.pullbackAlong_mono {L KY : Type u} [Field L] [Algebra Λ L] [Field KY] [Algebra Λ KY] (XY : PointSpace Λ KY)
    (η : Subalgebra Λ KY) (ρ : η →ₐ[Λ] L) (I : IdealSheaf Λ KY) {R0 R1 : Subalgebra Λ L} (h : R0 ≤ R1) :
    pullbackAlong XY η ρ I R0 ⊆ pullbackAlong XY η ρ I R1 := by
  apply spanIn_mono h
  rintro z ⟨x, RY, hRY, hle, hx, hρ, rfl⟩
  exact ⟨x, RY, hRY, hle, hx, fun y hy => h (hρ y hy), rfl⟩

end

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdealMonotonicity.formIdeal_subset_of_le {D : DivisorConstructionData Λ p e t} (X : TorsorPointExtension.GenericTorsorPoint D) {R' : Subalgebra Λ D.Hp.K} (hle : R' ≤ X.ξ) :
    D.formIdeal R' ⊆ D.formIdeal X.ξ :=
  pullToExtension_subset_of_le (fun _ _ h => pullbackAlong_mono _ _ _ _ h) D.xm.mem X.ξover hle

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdealMonotonicity.pullback_formIdeal_subset_of_le {D : DivisorConstructionData Λ p e t} (X : TorsorPointExtension.GenericTorsorPoint D) {x : Subalgebra Λ D.Hp.K} (hle : x ≤ X.ξ) :
    pullback D.Hp.F.X D.formIdeal x ⊆ D.formIdeal X.ξ := by
  apply Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals.spanIn_subset_of_subset_spanIn hle
  rintro g ⟨R, -, hdom, hg⟩
  exact formIdeal_subset_of_le X (hdom.1.trans hle) hg

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdealMonotonicity
