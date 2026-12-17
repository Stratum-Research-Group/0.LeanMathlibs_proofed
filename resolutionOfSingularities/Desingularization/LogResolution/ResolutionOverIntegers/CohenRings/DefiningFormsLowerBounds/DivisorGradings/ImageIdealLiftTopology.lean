import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointOverUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImageIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PointLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (imageIdeal ImageIdealIsCoherent NormSphereTopologyInduced)
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ne mt : ℕ} {s : Fin ne → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ}
variable {K KY : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
  {F : EquivariantBoundaryVariety Λ K 0} {FY : EquivariantBoundaryVariety Λ KY 0}

theorem cosupportedIn_imageIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (e : ClosedEmbedding F FY) {J : IdealSheaf Λ KY} (hJ : IsCoherentIdeal FY.X J)
    (hJc : IsCosupportedIn FY.X J FY.π) : IsCosupportedIn F.X (imageIdeal e J) F.π := by
  intro R hR f hf
  obtain ⟨RY, hRYX, hle, rfl⟩ := (e.pts R).1 hR
  rw [e.π_eq RY hRYX hle] at hf
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨hxR, n, hn⟩ := hJc RY hRYX hx
  have hop : IsOpenSubspace FY.X FY.X := ⟨subset_rfl, fun _ hR' => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).pt FY.var hR'⟩
  have hsp : spanIn RY (J RY) = J RY := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB).at_pt hop hJ hRYX).2.1
  have hn' : ((x ^ n : e.η) : KY) ∈ J RY := by
    rw [← hsp]; simpa using hn
  refine ⟨residueMap_mem_imageSubalgebra e x hxR, n, Submodule.subset_span ?_⟩
  exact ⟨RY, hRYX, hle, rfl, x ^ n, hn', map_pow _ _ _⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (imageIdeal ImageIdealIsCoherent NormSphereTopologyInduced)
universe u
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ne mt : ℕ} {s : Fin ne → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ}

theorem liftTopologyInduced_of_imageIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hI : ImageIdealIsCoherent.{u} Λ) :
    NormSphereTopologyInduced.{u} Λ := by
  intro K KY _ _ _ _ _ _ F FY e UY hUY w hw wY hwY hov hwU
  have hlift : ∀ w0 ∈ F.normSphere, ∃ wY0 ∈ FY.normSphere, e.PointOver wY0 w0 := fun w0 hw0 =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.pointLiftAllBases Λ K KY F FY ⟨e.η, e.mem, e.ρ, e.surj, e.ker, e.pts, e.π_eq, e.π_pre, e.off⟩ w0 hw0
  let g : F.normSphere → LocalSeminorm Λ KY := fun w0 => Classical.choose (hlift w0.1 w0.2)
  have hg : ∀ w0 : F.normSphere, g w0 ∈ FY.normSphere ∧ e.PointOver (g w0) w0.1 := fun w0 => Classical.choose_spec (hlift w0.1 w0.2)
  letI tX : TopologicalSpace (LocalSeminorm Λ K) := F.topology
  letI tY : TopologicalSpace (LocalSeminorm Λ KY) := FY.topology
  have hgc : Continuous g := by
    refine continuous_iInf_rng.2 (fun J => continuous_induced_rng.2 ?_)
    have heq : idealNorm FY.X J.1 ∘ g = idealNorm F.X (imageIdeal e J.1) ∘ Subtype.val := funext fun w0 =>
      idealNorm_image_eq hB hFN e J.2.1 (hg w0).2 (hg w0).1.1.1 (hg w0).1.1.2.2
    rw [heq]
    refine Continuous.comp ?_ continuous_subtype_val
    exact continuous_iInf_dom (i := ⟨imageIdeal e J.1, hI K KY F FY e J.1 J.2.1 J.2.2, cosupportedIn_imageIdeal hB e J.2.1 J.2.2⟩)
      continuous_induced_dom
  have hO : IsOpen (g ⁻¹' UY) := hUY.preimage hgc
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hO
  refine ⟨U, hU, ?_, ?_⟩
  · have h1 : (⟨w, hw⟩ : F.normSphere) ∈ g ⁻¹' UY := by
      show g ⟨w, hw⟩ ∈ UY
      rw [pointOver_unique hB hFN e (hg ⟨w, hw⟩).1.1.1 hwY.1.1 (hg ⟨w, hw⟩).2 hov]
      exact hwU
    rw [← hUeq] at h1
    exact h1
  · rintro w0 ⟨hw0U, hw0L⟩
    have h1 : (⟨w0, hw0L⟩ : F.normSphere) ∈ g ⁻¹' UY := by
      rw [← hUeq]; exact hw0U
    exact ⟨g ⟨w0, hw0L⟩, ⟨h1, (hg _).1⟩, (hg _).2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
