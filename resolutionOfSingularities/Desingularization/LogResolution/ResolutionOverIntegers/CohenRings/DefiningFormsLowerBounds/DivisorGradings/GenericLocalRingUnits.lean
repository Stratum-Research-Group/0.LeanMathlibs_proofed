import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueMapImageSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationAndImageLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageIdealLiftTopology
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointOverUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialPointsOverTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialVarietyAndBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormalizedStrictTransformOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormSphereTopologyOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapLocalSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms   Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
universe u

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]
variable {K KY : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
  {F : EquivariantBoundaryVariety Λ K 0} {FY : EquivariantBoundaryVariety Λ KY 0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.isIntegral_residueMap (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {B : Subalgebra Λ KY} (hB : B ≤ e.η) (x : e.η)
    (hx : IsIntegral B (x : KY)) : IsIntegral (imageSubalgebra e B) (e.ρ x) := by
  obtain ⟨p, hm, hp⟩ := hx
  let ψ : B →+* e.η := (Subalgebra.inclusion hB).toRingHom
  let φ : B →+* imageSubalgebra e B := (e.ρ.toRingHom.comp ψ).codRestrict (imageSubalgebra e B) (fun b => residueMap_mem_imageSubalgebra e _ b.2)
  have hc : (algebraMap (imageSubalgebra e B) K).comp φ = e.ρ.toRingHom.comp ψ := RingHom.ext fun _ => rfl
  have hc2 : algebraMap B KY = e.η.val.toRingHom.comp ψ := RingHom.ext fun _ => rfl
  have h0 : p.eval₂ ψ x = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ p ψ e.η.val.toRingHom x
    rw [← hc2] at this
    exact this.trans hp
  refine ⟨p.map φ, hm.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hc]
  have := Polynomial.hom_eval₂ p ψ e.ρ.toRingHom x
  have h2 : e.ρ.toRingHom (p.eval₂ ψ x) = 0 := by rw [h0, map_zero]
  exact this.symm.trans h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.imageSubalgebra_normalization_le (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {B : Subalgebra Λ KY} (hB : B ≤ e.η) :
    imageSubalgebra e (normalization B) ≤ normalization (imageSubalgebra e B) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
  exact mem_normalization.2 (isIntegral_residueMap e hB x (mem_normalization.1 hx))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.natCast_prime_ne_zero (L : Type u) [Field L] [Algebra Λ L] [FaithfulSMul Λ L] (p : ℕ) (hp : p.Prime) : (p : L) ≠ 0 := by
  rw [← map_natCast (algebraMap Λ L)]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective Λ L)).2 (Nat.cast_ne_zero.2 hp.ne_zero)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.one_mem_genericLocalRing_of_isAdmissibleIdeal (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {J : IdealSheaf Λ KY} (hJ : FY.IsAdmissibleIdeal FY.X J) : (1 : KY) ∈ J e.η := by
  have hpπ : (FY.p : KY) ∈ pullback FY.X FY.π e.η := by
    rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).pull_self FY.var FY.idl e.mem]; exact FY.pπ _ e.mem
  obtain ⟨hpη, n, hn⟩ := hJ.2.2 e.η e.mem hpπ
  have hu : IsUnitIn e.η ((FY.p : KY) ^ n) := by
    have h1 : e.ρ ⟨(FY.p : KY), hpη⟩ ≠ 0 := by
      have : (⟨(FY.p : KY), hpη⟩ : e.η) = (FY.p : e.η) := Subtype.ext (by simp)
      rw [this, map_natCast]; exact natCast_prime_ne_zero (Λ := Λ) K FY.p FY.p_prime
    exact AwayLocalization.isUnitIn_pow (isUnitIn_genericLocalRing_of_residueMap_ne_zero e h1) n
  have hsp : spanIn e.η (J e.η) = J e.η := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).at_pt ⟨subset_rfl, fun _ hR' => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ).pt FY.var hR'⟩ hJ.1 e.mem).2.1
  rw [← hsp]
  have : ((FY.p : KY) ^ n)⁻¹ * (FY.p : KY) ^ n = 1 := inv_mul_cancel₀ hu.2.1
  rw [← this]
  change _ ∈ Submodule.span e.η (J e.η)
  have hs := Submodule.smul_mem (Submodule.span e.η (J e.η)) (⟨_, hu.2.2⟩ : e.η) hn
  simpa [Subalgebra.smul_def] using hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.mem_imageIdeal_imageSubalgebra_iff (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {J : IdealSheaf Λ KY} {R0 : Subalgebra Λ KY} (hR0 : R0 ∈ FY.X) (hle : R0 ≤ e.η)
    {g : K} : g ∈ imageIdeal e J (imageSubalgebra e R0) ↔ ∃ x : e.η, (x : KY) ∈ J R0 ∧ e.ρ x = g := by
  constructor
  · rintro ⟨RY, hRY, hle', himg, x, hx, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFrobeniusLiftBase⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.ex (Λ := Λ)
    have := image_injOn hFrobeniusLiftBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.finiteNormalization_of_frobeniusLiftBase hFrobeniusLiftBase) e hRY hR0 hle' hle himg
    subst this
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨R0, hR0, hle, rfl, x, hx, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.isUnitIn_genericLocalRing_of_dvd (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {J : IdealSheaf Λ KY} (hJ : FY.IsAdmissibleIdeal FY.X J) {R0 : Subalgebra Λ KY}
    (hR0 : R0 ∈ FY.X) (hle : R0 ≤ e.η) {j0 : KY} (hj0 : j0 ∈ J R0) (hne : j0 ≠ 0)
    (hdiv : ∀ f ∈ J R0, f / j0 ∈ e.η) : IsUnitIn e.η j0 := by
  have h1 := one_mem_genericLocalRing_of_isAdmissibleIdeal e hJ
  rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).gen FY.var hJ.1 hR0 e.mem hle] at h1
  have hsub : Submodule.span e.η (J R0) ≤ Submodule.span e.η {j0} := by
    rw [Submodule.span_le]
    intro f hf
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨f / j0, hdiv f hf⟩, ?_⟩
    rw [Subalgebra.smul_def]; simp [div_mul_cancel₀ f hne]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hsub h1)
  rw [Subalgebra.smul_def] at ha
  have hj : j0⁻¹ = (a : KY) := (eq_inv_of_mul_eq_one_left ha).symm
  exact ⟨hle (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal FY.var hJ.1 hR0 hj0), hne, hj ▸ a.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform
