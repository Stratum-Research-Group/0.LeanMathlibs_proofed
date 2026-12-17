import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ProjectiveChartNormal
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ProjectiveClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ProjectiveClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure (isHomogeneous_of_rank_zero isHomogeneous_subalgebra_of_rank_zero le_of_mem_spec)
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {sb : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
  {KY : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] {N : ℕ}

theorem isNormalVariety_projectiveClosure (hD : FrobeniusLiftBase Λ p κ red sb t φ) {FY : EquivariantBoundaryVariety Λ KY 0} {s : Fin (N + 1) → KY} (h : IsOpenInProjectiveSpaceWith FY N s) :
    IsNormalVariety (projectiveClosure (k := Λ) s) := by
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  refine ⟨⟨Set.range (projectiveChart (k := Λ) s), Set.finite_range _, Set.range_nonempty _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact isNormalAffineChart_projectiveChart hD h a
  · simp only [projectiveClosure, Set.biUnion_range]
  · intro R hR R' hR' O hO h1 h2
    exact eq_of_dominates_of_mem_projectiveClosure hB h.1 hR hR' hO h1 h2

theorem isCoveredByHomogeneousCharts_projectiveClosure (hD : FrobeniusLiftBase Λ p κ red sb t φ) {FY : EquivariantBoundaryVariety Λ KY 0} {s : Fin (N + 1) → KY} (h : IsOpenInProjectiveSpaceWith FY N s) (G : TorusGrading Λ KY 0) :
    G.IsCoveredByHomogeneousCharts (projectiveClosure (k := Λ) s) := by
  intro R hR
  simp only [projectiveClosure, Set.mem_iUnion] at hR
  obtain ⟨a, ha⟩ := hR
  exact ⟨_, isNormalAffineChart_projectiveChart hD h a, isHomogeneous_subalgebra_of_rank_zero G _, ha, Set.subset_iUnion (fun a => spec (projectiveChart (k := Λ) s a)) a⟩

theorem isQuasiProjectiveOn_projectiveClosure (hD : FrobeniusLiftBase Λ p κ red sb t φ) {FY : EquivariantBoundaryVariety Λ KY 0} {s : Fin (N + 1) → KY} (h : IsOpenInProjectiveSpaceWith FY N s) (G : TorusGrading Λ KY 0) :
    IsQuasiProjectiveOn G (projectiveClosure (k := Λ) s) := by
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  have hV := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD
  have hW := isNormalVariety_projectiveClosure hD h
  refine ⟨Set.range s, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨h.1 i, isHomogeneous_of_rank_zero G _, projectiveChart (k := Λ) s i, isNormalAffineChart_projectiveChart hD h i, isHomogeneous_subalgebra_of_rank_zero G _, ?_⟩
    ext R
    constructor
    · intro hR
      refine ⟨Set.mem_iUnion.2 ⟨i, hR⟩, ?_⟩
      rintro _ ⟨l, rfl⟩
      exact le_of_mem_spec hR (div_mem_projectiveChart s i l)
    · rintro ⟨hRW, hR⟩
      refine hV.chart_mem hW (Set.subset_iUnion (fun a => spec (projectiveChart (k := Λ) s a)) i) hRW ?_
      exact Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hR _ ⟨l, rfl⟩)
  · intro R hR
    simp only [projectiveClosure, Set.mem_iUnion] at hR
    obtain ⟨a, ha⟩ := hR
    refine ⟨s a, ⟨a, rfl⟩, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact le_of_mem_spec ha (div_mem_projectiveChart s a l)

theorem ambientHasQuasiProjectiveSections (hD : FrobeniusLiftBase Λ p κ red sb t φ) : Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientHasQuasiProjectiveSections.{u} Λ := by
  intro KY _ _ _ FY N s h
  have hV := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD
  have hne : FY.X.Nonempty := ⟨_, hV.top FY.var⟩
  exact nonempty_quasiProjectiveSections_of_isQuasiProjectiveOn FY (isQuasiProjectiveOn_of_isOpenSubspace (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD) hV (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) (isNormalVariety_projectiveClosure hD h) (isCoveredByHomogeneousCharts_projectiveClosure hD h FY.G)
    (isQuasiProjectiveOn_projectiveClosure hD h FY.G) h.2.1 FY.inv hne) hne

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ProjectiveClosure
