import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FinsetSumOfClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SpecializationQuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.RadiusTorsorQuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.OpenModelQuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity.nonempty_quasiProjectiveSections_torsorFrame (D : DivisorConstructionData.{u} Λ p e t) : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.QuasiProjectiveSections D.Hp.F) := by
  have hQuasiProjectiveSections : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.QuasiProjectiveSections D.H.F) := D.levelHypotheses.2.2.2.1
  obtain ⟨J, hJ, hXJ⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.modelProperties Λ).self D.H.F).1
  have hop : IsOpenSubspace D.H.F.X (normalizedBlowup D.H.F.X J) := by
    rw [← hXJ]; exact ⟨subset_rfl, fun R hR => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ).pt D.H.F.var hR⟩
  have hr : 0 < D.S.radiusExponent := by show 0 < 4 * (D.S.N + m + e + 2) + 1; omega
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.radiusTorsorHasQuasiProjectiveSections_of_openModel Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.gradingProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.modelProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.krullDomainProperty Λ)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizationFinite Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizationInvariant Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.openModelHasQuasiProjectiveSections_of_chartAxioms Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizedBlowupProperties Λ))
    D.H.K D.j D.H.F J D.H.F.X D.H.F.π unitIdeal D.S.radiusExponent D.Hp.K D.Tp D.Hp.F hQuasiProjectiveSections hJ hop ⟨⊤, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ).top D.H.F.var⟩
    D.H.F.inv hr D.thyp.1 D.thyp.2.1 D.thyp.2.2.1 D.thyp.2.2.2.1 D.isRadiusTorsorFrame.1 D.isRadiusTorsorFrame.2.1 D.isRadiusTorsorFrame.2.2.1
    D.isRadiusTorsorFrame.2.2.2.2.2.1 D.isRadiusTorsorFrame.2.2.2.2.2.2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity.exists_frame_blowupSpace_quasiProjectiveSections (D : DivisorConstructionData.{u} Λ p e t) (hne : D.blowupSpace.Nonempty) :
    ∃ F1 : EquivariantBoundaryVariety Λ D.Hp.K (D.j + 1), F1.X = D.blowupSpace ∧ F1.G = D.Hp.F.G ∧ Nonempty (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.QuasiProjectiveSections F1) := by
  have hmod : D.Hp.F.IsBlowupModel D.blowupSpace := ⟨D.JJ, D.q, rfl⟩
  have hvar := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizedBlowupProperties Λ).var D.Hp.F.var D.q.1
  have hinv : D.Hp.F.G.IsCoveredByHomogeneousCharts D.blowupSpace := hvar.2.2.2 D.Hp.F.G D.Hp.F.inv D.q.2.1
  have hop : IsOpenSubspace D.blowupSpace D.blowupSpace := ⟨subset_rfl, fun R hR => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ).pt hvar.1 hR⟩
  obtain ⟨F1, hX, hG, hπ, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.frameOfHomogeneousOpen Λ D.Hp.K (D.j + 1) D.Hp.F D.blowupSpace D.blowupSpace hmod hop hne hinv
  have hq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.openModelHasQuasiProjectiveSections_of_chartAxioms Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizedBlowupProperties Λ) D.Hp.K (D.j + 1) D.Hp.F D.JJ
    D.blowupSpace F1 (nonempty_quasiProjectiveSections_torsorFrame D) D.q hop hne hinv hX hG (fun R _ => by rw [hπ])
  exact ⟨F1, hX, hG, hq⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.divisorHasQuasiProjectiveSections (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : DivisorHasQuasiProjectiveSections Λ p κ red s t φ := by
  intro hFrobeniusLiftBase
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hFrobeniusLiftBase; haveI := hFrobeniusLiftBase.isDomain; haveI := hFrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase; haveI := hFrobeniusLiftBase.charZero
  intro D P F' hX _ hpc
  obtain ⟨F1, hX1, hG1, hQ1⟩ := exists_frame_blowupSpace_quasiProjectiveSections D ⟨P.η, P.ηmem⟩
  obtain ⟨A, hA, hAinv, hηA, hAsub, hcl⟩ := P.ηhom
  let N : Submodule Λ D.Hp.K := (Submodule.span P.η {P.f}).restrictScalars Λ
  have hNU : ∀ x, x ∈ nonUnitsIn P.η ↔ x ∈ N := fun x => by
    rw [P.ηmax]; exact Iff.rfl
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.specializationHasQuasiProjectiveSections_of_chartAxioms Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.gradingProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizationFinite Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizationInvariant Λ)
    D.Hp.K (D.j + 1) F1 P.η P.K' P.ρ F' hQ1 (hX1 ▸ P.ηmem) ?_ P.surj P.ker ?_ ?_
  · rw [hG1, hX1]
    refine ⟨A, hA, hAinv, hηA, hAsub, fun a ha hna => ?_⟩
    have hset : {x | x ∈ A ∧ x ∈ nonUnitsIn P.η ∧ ∃ l, x ∈ D.Hp.F.G.pc l} =
        {x | x ∈ A ∧ x ∈ N ∧ ∃ l, x ∈ D.Hp.F.G.pc l} := by
      ext x; simp only [Set.mem_ofPred_eq, hNU]
    have hcl' := hcl a ha hna
    rw [hset] at hcl'
    obtain ⟨L, al, hal, rfl⟩ := exists_finset_sum_eq_of_mem_closure A N D.Hp.F.G.pc hcl'
    exact ⟨L, al, fun l hl => ⟨(hal l hl).1, (hal l hl).2.1, (hNU _).2 (hal l hl).2.2⟩, rfl⟩
  · rw [hX]
    rintro R' ⟨R, hR, hle, rfl, -⟩
    exact ⟨R, hX1 ▸ hR, hle, rfl⟩
  · intro l
    rw [hpc l, hG1]
    ext z
    simp [DivisorPointData.gradingPiece]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
