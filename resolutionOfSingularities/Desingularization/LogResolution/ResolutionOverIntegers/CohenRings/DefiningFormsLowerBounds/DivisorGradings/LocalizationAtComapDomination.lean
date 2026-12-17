import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorFrameBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorImageInZeroLocusOfForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.StandardChartRatio
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UniformCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericPointCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DescentAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueAlgEquivDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelFieldTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CompatibleGenericPointMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneralizationOfVanishingForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorusCoordinatePowerBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LocalizationKrullDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.dominates_localizationAt_comap {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {Q Ra : Subalgebra Λ K} (I : Ideal Q) [hI : I.IsPrime]
    (haQ : Ra ≤ Q) : Dominates (localizationAt Q I) (localizationAt Ra (I.comap (Subalgebra.inclusion haQ))) := by
  have hle : localizationAt Ra (I.comap (Subalgebra.inclusion haQ)) ≤ localizationAt Q I := by
    unfold localizationAt
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (haQ hx))
    · exact Algebra.subset_adjoin (Or.inr ⟨Subalgebra.inclusion haQ b, hb, rfl⟩)
  refine ⟨hle, fun x hx => ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.mem_nonUnitsIn_localizationAt_iff (inferInstance : (I.comap (Subalgebra.inclusion haQ)).IsPrime)] at hx
  rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.mem_nonUnitsIn_localizationAt_iff hI]
  refine Submodule.span_mono ?_ (spanIn_subset_spanIn_of_le hle hx)
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨Subalgebra.inclusion haQ b, hb, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.isLocalSubalgebra_imageInResidueField {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] {η : Subalgebra Λ L}
    (ρ : η →ₐ[Λ] L') {RV : Subalgebra Λ L} (hRV : IsLocalSubalgebra RV) (hle : RV ≤ η) : IsLocalSubalgebra (imageInResidueField η ρ RV) := by
  have key : ∀ b : η, (b : L) ∈ RV → IsUnitIn RV (b : L) → IsUnitIn (imageInResidueField η ρ RV) (ρ b) := by
    intro b hb hu
    have hinv : (⟨(b : L)⁻¹, hle hu.2.2⟩ : η) * b = 1 := Subtype.ext (by
      show (b : L)⁻¹ * (b : L) = 1
      exact inv_mul_cancel₀ hu.2.1)
    have h1 : ρ ⟨(b : L)⁻¹, hle hu.2.2⟩ * ρ b = 1 := by rw [← map_mul, hinv, map_one]
    refine ⟨⟨b, hb, rfl⟩, right_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left h1]
    exact ⟨⟨(b : L)⁻¹, hle hu.2.2⟩, hu.2.2, rfl⟩
  rintro _ ⟨a, ha, rfl⟩
  rcases hRV (a : L) ha with h | h
  · exact Or.inl (key a ha h)
  · right
    convert key (1 - a) (show 1 - (a : L) ∈ RV from RV.sub_mem RV.one_mem ha) h using 1
    simp [map_sub]

variable [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.localizationAt_comap_eq_of_isNormalVariety {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {W : PointSpace Λ K} (hW : IsNormalVariety W)
    {Q : Subalgebra Λ K} (I : Ideal Q) [I.IsPrime] {Ra Rb : Subalgebra Λ K} (ha : Ra ∈ W) (hb : Rb ∈ W)
    (haQ : Ra ≤ Q) (hbQ : Rb ≤ Q) :
    localizationAt Ra (I.comap (Subalgebra.inclusion haQ)) = localizationAt Rb (I.comap (Subalgebra.inclusion hbQ)) := by
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ
  have hLa : localizationAt Ra (I.comap (Subalgebra.inclusion haQ)) ∈ W := ((hV.gen hW ha).1 ⟨_, inferInstance, rfl⟩).1
  have hLb : localizationAt Rb (I.comap (Subalgebra.inclusion hbQ)) ∈ W := ((hV.gen hW hb).1 ⟨_, inferInstance, rfl⟩).1
  exact hV.dom_eq hW hLa hLb (NormalAffineChart.isLocalSubalgebra_localizationAt inferInstance) (dominates_localizationAt_comap I haQ) (dominates_localizationAt_comap I hbQ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.le_ambientPoint_of_map_mem_divisorPoint {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {RY : Subalgebra Λ D.S.KY} (hRY : RY ∈ D.S.FY.X) (hle : RY ≤ D.ym.η)
    (hmap : ∀ y : D.ym.η, (y : D.S.KY) ∈ RY → algebraMap D.H.K D.Hp.K (D.ym.ρ y) ∈ P.η) : RY ≤ P.ηY := by
  let φ : D.ym.η →ₐ[Λ] D.Hp.K := (IsScalarTower.toAlgHom Λ D.H.K D.Hp.K).comp D.ym.ρ
  let Q : Subalgebra Λ D.S.KY := (P.η.comap φ).map D.ym.η.val
  have hQ : Q ≤ D.ym.η := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hφ : ∀ q : Q, φ (Subalgebra.inclusion hQ q) ∈ P.η := by
    rintro ⟨_, z, hz, rfl⟩
    have : Subalgebra.inclusion hQ ⟨_, z, hz, rfl⟩ = z := Subtype.ext rfl
    rw [this]; exact hz
  let ψ : Q →ₐ[Λ] P.K' := P.ρ.comp ((φ.comp (Subalgebra.inclusion hQ)).codRestrict P.η hφ)
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hRQ : RY ≤ Q := fun y hy => ⟨⟨y, hle hy⟩, hmap ⟨y, hle hy⟩ hy, rfl⟩
  have hYQ : P.ηY ≤ Q := fun y hy => ⟨⟨y, P.ηYle hy⟩, (P.ρYeq ⟨y, hy⟩).1, rfl⟩
  have e := localizationAt_comap_eq_of_isNormalVariety D.S.FY.var (RingHom.ker ψ) hRY P.ηYmem hRQ hYQ
  have hψY : ∀ b : P.ηY, ψ (Subalgebra.inclusion hYQ b) = P.ρY b := by
    intro b
    obtain ⟨h, hb⟩ := P.ρYeq b
    rw [hb]; rfl
  have e2 : localizationAt P.ηY ((RingHom.ker ψ).comap (Subalgebra.inclusion hYQ)) ≤ P.ηY := by
    unfold localizationAt
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hx
    · have h1 : P.ρY b ≠ 0 := by
        intro h0; apply hb; rw [Ideal.mem_comap, RingHom.mem_ker, hψY]; exact h0
      have h2 : IsUnitIn P.ηY (b : D.S.KY) := by
        by_contra h; exact h1 ((P.ρYker b).2 h)
      exact h2.2.2
  intro y hy
  apply e2
  rw [← e]
  exact Algebra.subset_adjoin (Or.inl hy)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates
