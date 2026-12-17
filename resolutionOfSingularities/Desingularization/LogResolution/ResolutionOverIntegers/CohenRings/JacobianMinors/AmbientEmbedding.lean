import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.VeroneseReembedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.HyperplaneCoordinateIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.AmbientClosedEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.IndependenceSpreading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.ProjectiveEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.QuasiProjectiveStructureNearPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K KY : Type u} [CommRing k] [Field K] [Algebra k K] [Field KY] [Algebra k KY]

def ClosedSubvarietyEmbedding.toClosedSubvarietyEmbedding {F : EquivariantBoundaryVariety k K 0} {FY : EquivariantBoundaryVariety k KY 0} (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ClosedSubvarietyEmbedding F FY :=
  ⟨e.η, e.mem, e.ρ, e.surj, e.ker, e.pts, e.π_eq, e.π_pre, e.off⟩
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift in
theorem exists_ambient_closedSubvarietyEmbedding (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (s₀ : Fin (N + 1) → K) (hs : ∀ a, s₀ a ≠ 0)
    (hXo : IsOpenSubspace F.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveClosure (k := Λ) s₀)) :
    ∃ (KY : Type u) (_ : Field KY) (_ : Algebra Λ KY) (_ : FaithfulSMul Λ KY) (FY : EquivariantBoundaryVariety Λ KY 0)
      (e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ClosedSubvarietyEmbedding F.toEquivariantBoundaryVariety FY) (y : Fin (N + 1) → KY), FY.p = p ∧ (∀ a, y a ≠ 0) ∧
      IsOpenSubspace FY.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveClosure (k := Λ) y) ∧ AlgebraicIndependent Λ (fun i : Fin N => y i.succ / y 0) ∧
      (∀ x : KY, ∃ a ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) y 0, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) y 0, b ≠ 0 ∧ x = a / b) ∧
      ∀ i a, ∃ h : y i / y a ∈ e.η, e.ρ ⟨_, h⟩ = s₀ i / s₀ a := by
  have := hD.isDomain
  haveI := CotangentIndependence.isRegularLocalRing_of_frobeniusLiftBase hD
  exact ⟨PolynomialFractionField Λ N, inferInstance, inferInstance, inferInstance, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift.ambientVariety F.toEquivariantBoundaryVariety hs hXo,
    ClosedSubvarietyEmbedding.toClosedSubvarietyEmbedding (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift.closedEmbedding F.toEquivariantBoundaryVariety hs hXo), homogeneousCoordinates Λ N, F.pe, homogeneousCoordinates_ne_zero,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift.isOpenSubspace_projectiveLiftSpace F.toEquivariantBoundaryVariety hs hXo, algebraicIndependent_chartZeroCoordinates, isFractionField_homogeneousCoordinates_zero,
    fun i a => ⟨(div_mem_localizationAtKernel_and_residue_eq hs i a).1, (div_mem_localizationAtKernel_and_residue_eq hs i a).2⟩⟩

theorem existsAmbientEmbeddingSameCharts : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsAmbientEmbeddingSameCharts Λ p κ red s t φ := by
  intro hD K _ _ _ F hQ w hw
  obtain ⟨N, s₀, hs, hO⟩ := hQ
  have hu : w.R ∈ F.X := hw.1.1
  have h1 : (1 : K) ∈ F.π w.R := hw.1.2.1
  obtain ⟨d, hd, G, hG, hGπ, hGu⟩ := existsHomogeneousFormInBoundaryUnitAt Λ p κ red s t φ hD K F.toEquivariantBoundaryVariety N s₀ hs hO w.R hu h1
  have hne : MvPolynomial.aeval s₀ G ≠ 0 := by
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hO.1 hu)
    have hU := hGu b (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.HomogeneousBoundaryIdeal.le_of_mem_spec hb)
    have e1 : s₀ = fun i => s₀ b * (s₀ i / s₀ b) := by
      funext i; rw [mul_div_cancel₀ _ (hs b)]
    rw [e1, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.HomogeneousBoundaryIdeal.aeval_const_mul_of_isHomogeneous hG]
    exact mul_ne_zero (pow_ne_zero _ (hs b)) hU.2.1
  obtain ⟨N', s', hs', hO', hV'⟩ := existsVeroneseReembeddingWithForm Λ K F.X N s₀ d G hd hG hs hO hne
  obtain ⟨KY, fY, aY, fsY, FY, e, y, hFYp, hy, hOY, hind, hfrac, hρ⟩ :=
    exists_ambient_closedSubvarietyEmbedding Λ p κ red s t φ hD K F N' s' hs' hO'
  have hπ' : ∀ a, ∀ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) s' a ≤ R → s' (Fin.last N') / s' a ∈ F.π R := by
    intro a R hR ha
    obtain ⟨b, hb, c, hc, heq⟩ := hV' a R hR ha
    rw [heq]
    exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.HomogeneousBoundaryIdeal.mul_mem_boundaryIdeal F.toEquivariantBoundaryVariety hR (hGπ b R hR hb) hc.1
  have hOne := hyperplaneCoordinateIdeal_of_idealSheafProperties Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) hD K KY F.toEquivariantBoundaryVariety FY e N' s' y hFYp F.algebraMap_mem_boundaryIdeal
    hy hOY hind hρ hπ'
  refine ⟨KY, fY, aY, fsY, FY, hFYp, N', y, ⟨hy, hOY, hind, hfrac⟩, e, parameterRatioIdeal p t y (Fin.last N'),
    ⟨hOne.1, hOne.2.1, hOne.2.2.1, Fin.last N', fun a R _ hRs =>
      parameterRatioIdeal_eq_spanIn p t hy (Fin.last N') a (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.HomogeneousBoundaryIdeal.le_of_mem_spec hRs)⟩, ?_⟩
  intro wY hwY hov
  refine seminormBlowupIdealNeZero Λ p κ red s t φ hD K KY F.toEquivariantBoundaryVariety FY e N' s' y hy hOY hρ w hw ?_ wY hwY hov
  intro a ha
  obtain ⟨b, hb, c, hc, heq⟩ := hV' a w.R hu ha
  rw [heq]
  exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.HomogeneousBoundaryIdeal.isUnitIn_mul (hGu b hb) hc

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
