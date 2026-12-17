import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.QuasiProjectiveBaseChangeMixedChar
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.QuasiProjectiveCubeData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ProjectiveClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.AmbientEmbedding
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.CubeQuasiProjectivity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange.IdealOfSpan
universe u

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift in
theorem nonemptyQuasiProjectiveData_of_frobeniusLiftBase {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {eb m : ℕ} {sb : Fin eb → k} {t : Fin m → k} {φ : k →+* k} (hD : FrobeniusLiftBase k p κ red sb t φ)
    (hFN : FiniteNormalization k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints.EquivariantCubeOfChainDomain.NonemptyQuasiProjectiveDataOfIsQuasiProjective k := by
  intro K K' _ _ _ _ _ _ _ F₀ F hb hQP hX _
  obtain ⟨N, s, hs, hXo⟩ := hQP
  have := hD.isDomain
  have := hD.isRegularLocalRing
  let FY := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift.ambientVariety F₀ hs hXo
  let e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift.closedEmbedding F₀ hs hXo
  obtain ⟨QY⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ProjectiveClosure.ambientHasQuasiProjectiveSections hD _ FY N (homogeneousCoordinates k N)
    ⟨homogeneousCoordinates_ne_zero, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift.isOpenSubspace_projectiveLiftSpace F₀ hs hXo, algebraicIndependent_chartZeroCoordinates, isFractionField_homogeneousCoordinates_zero⟩
  have hhom : ∃ Ach : Subalgebra k (PolynomialFractionField k N), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ FY.G.IsHomogeneous Ach ∧ e.η ∈ spec Ach ∧ spec Ach ⊆ FY.X ∧
      ∀ a ∈ Ach, a ∈ nonUnitsIn e.η → ∃ (L : Finset (Fin 0 → ℤ)) (al : (Fin 0 → ℤ) → PolynomialFractionField k N),
        (∀ l ∈ L, al l ∈ Ach ∧ al l ∈ FY.G.pc l ∧ al l ∈ nonUnitsIn e.η) ∧ a = ∑ l ∈ L, al l := by
    obtain ⟨A, hA, hAi, hηA, hAX⟩ := FY.inv e.η e.mem
    refine ⟨A, hA, hAi, hηA, hAX, fun a ha hna => ⟨{0}, fun _ => a, ?_, by simp⟩⟩
    intro l _
    exact ⟨ha, by rw [piece_eq_top_of_zero]; trivial, hna⟩
  have hpts : F₀.X ⊆ {R' | ∃ R ∈ FY.X, R ≤ e.η ∧ R' = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.specializationImage e.η e.ρ R} := by
    intro R hR
    obtain ⟨RY, hRY, hle, rfl⟩ := (e.pts R).1 hR
    exact ⟨RY, hRY, hle, rfl⟩
  have hpc : ∀ l, (F₀.G.pc l : Set K) = e.ρ '' {x : e.η | (x : PolynomialFractionField k N) ∈ FY.G.pc l} := by
    intro l
    rw [piece_eq_top_of_zero, piece_eq_top_of_zero]
    ext x
    simp only [Submodule.top_coe, Set.mem_univ, true_iff, Set.mem_image]
    obtain ⟨y, rfl⟩ := e.surj x
    exact ⟨y, trivial, rfl⟩
  obtain ⟨Q⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToHomogeneousClosedSubspace_of_normalizationInvariant k (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hD) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties k hD) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hD) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hD) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite k hD hFN)
    (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationInvariant k hD hFN) _ 0 FY e.η K e.ρ F₀ ⟨QY⟩ e.mem hhom e.surj e.ker hpts hpc
  exact nonempty_quasiProjectiveSections_of_bijective hb F₀ F hX Q
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.CubeQuasiProjectivity
