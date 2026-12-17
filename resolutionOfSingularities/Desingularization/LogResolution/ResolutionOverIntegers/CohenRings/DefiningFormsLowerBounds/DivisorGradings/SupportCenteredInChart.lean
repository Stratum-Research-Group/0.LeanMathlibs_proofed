import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
universe u

namespace ClosedSupportEmbedding
variable {k K KY : Type u} [CommRing k] [Field K] [Algebra k K] [Field KY] [Algebra k KY]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ClosedSupportEmbedding.toClosedEmbedding {F : EquivariantBoundaryVariety k K 0} {FY : EquivariantBoundaryVariety k KY 0} (e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ClosedSubvarietyEmbedding F FY) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY :=
  ⟨e.η, e.mem, e.ρ, e.surj, e.ker, e.pts, e.π_eq, e.π_pre, e.off⟩

end ClosedSupportEmbedding

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.support_isCentredInChart_of_center (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : SupportInChartOfCentred Λ p κ red s t φ := by
  intro _ S b hcb
  let e' := ClosedSupportEmbedding.toClosedEmbedding S.e
  obtain ⟨R, hRX, hc, hR⟩ := hcb
  obtain ⟨hle, hwR, hv⟩ := S.hover
  obtain ⟨⟨hwYX, -, RY, hRYX, hcY⟩, -⟩ := S.near.1 (Set.mem_singleton S.wY)
  have hRYle : RY ≤ S.e.η := hcY.1.trans hle
  have hloc : IsLocalSubalgebra RY := isLocalSubalgebra_of_mem S.FY.var hRYX
  have hR'X : imageSubalgebra e' RY ∈ S.F.X := (S.e.pts _).2 ⟨RY, hRYX, hRYle, rfl⟩
  have hc' : S.w.IsCentredAt (imageSubalgebra e' RY) := by
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨y, hyT, rfl⟩ := (mem_imageSubalgebra e').1 hf
      rw [hwR]; exact (mem_imageSubalgebra e').2 ⟨y, hcY.1 hyT, rfl⟩
    · obtain ⟨y, hyT, rfl⟩ := (mem_imageSubalgebra e').1 hf
      have hvy : S.w.v (e'.ρ y) = S.wY.v y := (hv y (hcY.1 hyT)).symm
      rw [hvy, isUnitIn_imageSubalgebra_iff e' hRYle hloc y hyT]
      exact hcY.2 _ hyT
  obtain rfl := eq_of_isCentredAt S.F.var hRX hR'X hc hc'
  have hproj := S.isOpenInProjectiveSpace.2.1.1 hRYX
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hproj
  have hchart : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) S.s a ≤ RY := by
    obtain ⟨q, -, rfl⟩ := ha; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.le_localizationAt _ q
  have hsa : ∀ i, S.s i / S.s a ∈ RY := fun i => hchart (Algebra.subset_adjoin ⟨i, rfl⟩)
  let z : S.e.η := ⟨S.s b / S.s a, hRYle (hsa b)⟩
  obtain ⟨yab, hyab, hyabR⟩ := hR a
  have hzy : z * yab = 1 := Subtype.ext (by
    simp only [z, Subalgebra.coe_mul, hyab, OneMemClass.coe_one]
    have := S.isOpenInProjectiveSpace.1 a; have := S.isOpenInProjectiveSpace.1 b; field_simp)
  have hρ : S.e.ρ z * S.e.ρ yab = 1 := by rw [← map_mul, hzy, map_one]
  have hzU : IsUnitIn (imageSubalgebra e' RY) (S.e.ρ z) := by
    refine ⟨residueMap_mem_imageSubalgebra e' z (hsa b), fun h0 => ?_, ?_⟩
    · rw [h0, zero_mul] at hρ; exact zero_ne_one hρ
    · rw [← eq_inv_of_mul_eq_one_right hρ]; exact hyabR
  have hzU' := (isUnitIn_imageSubalgebra_iff e' hRYle hloc z (hsa b)).1 hzU
  intro i
  have h1 : S.s i / S.s b = S.s i / S.s a * (S.s b / S.s a)⁻¹ := by
    have := S.isOpenInProjectiveSpace.1 a; have := S.isOpenInProjectiveSpace.1 b; field_simp
  rw [h1]
  exact hcY.1 (RY.mul_mem (hsa i) hzU'.2.2)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
