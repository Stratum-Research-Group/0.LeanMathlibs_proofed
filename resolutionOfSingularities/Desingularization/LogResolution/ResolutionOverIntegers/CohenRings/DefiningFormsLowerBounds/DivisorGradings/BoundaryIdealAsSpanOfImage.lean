import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorusCoordinatePowerBoundary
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
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LocalizationAtComapDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
universe u
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.map_mem_spanIn_of_map_generators_mem_spanIn {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] {η : Subalgebra Λ L}
    (ρ : η →ₐ[Λ] L') {R1 : Subalgebra Λ L} (hR1 : R1 ≤ η) {R : Subalgebra Λ L'}
    (hR : ∀ c : η, (c : L) ∈ R1 → ρ c ∈ R) {M : Set L'} {G : Set L}
    (hG : ∀ g ∈ G, ∃ h : g ∈ η, ρ ⟨g, h⟩ ∈ spanIn R M) : ∀ w ∈ spanIn R1 G, ∃ h : w ∈ η, ρ ⟨w, h⟩ ∈ spanIn R M := by
  intro w hw
  unfold spanIn at hw
  induction hw using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero =>
    refine ⟨η.zero_mem, ?_⟩
    have : (⟨0, η.zero_mem⟩ : η) = 0 := rfl
    rw [this, map_zero]; exact zero_mem _
  | add a b _ _ ha hb =>
    obtain ⟨h1, i1⟩ := ha; obtain ⟨h2, i2⟩ := hb
    refine ⟨η.add_mem h1 h2, ?_⟩
    have : (⟨a + b, η.add_mem h1 h2⟩ : η) = ⟨a, h1⟩ + ⟨b, h2⟩ := rfl
    rw [this, map_add]; exact add_mem i1 i2
  | smul c a _ ha =>
    obtain ⟨h1, i1⟩ := ha
    refine ⟨η.mul_mem (hR1 c.2) h1, ?_⟩
    have : (⟨c • a, η.mul_mem (hR1 c.2) h1⟩ : η) = ⟨c, hR1 c.2⟩ * ⟨a, h1⟩ := rfl
    rw [this, map_mul]
    exact Submodule.smul_mem _ (⟨_, hR ⟨c, hR1 c.2⟩ c.2⟩ : R) i1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.spanIn_singleton_subset {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {a : K} (ha : a ∈ R) :
    spanIn R {a} ⊆ R := by
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  exact R.mul_mem c.2 ha

variable [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.boundaryIdeal_subset {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
    {R : Subalgebra Λ K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAsub⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ).pt F.var hR
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A hA hAsub
  rw [hS R hRA]
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem s hs => exact RadiusTorsor.le_of_mem_spec hRA (hSA hs)
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul c a _ ha => exact R.mul_mem c.2 ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.exists_boundaryIdeal_eq_spanIn_image {D : DivisorConstructionData Λ p e t} (R1 : Subalgebra Λ D.Hp.K) (hR1 : R1 ∈ D.Hp.F.X) :
    ∃ R₀ ∈ D.H.F.X, R₀ ≤ comapBase (K := D.H.K) R1 ∧
      D.Hp.F.π R1 = spanIn R1 ((algebraMap D.H.K D.Hp.K) '' D.H.F.π R₀) := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.modelProperties Λ
  have hHv : IsNormalVariety D.H.F.X := (hM.var (hM.self D.H.F).1).1
  have hπR1 := D.isRadiusTorsorFrame.2.2.2.1 R1 hR1
  have hR1' := hR1
  rw [D.isRadiusTorsorFrame.2.2.1] at hR1'
  obtain ⟨A, m₁, m₂, hD, hRB⟩ := hR1'
  obtain ⟨R₀, hR₀, hdom, he⟩ := HomogeneousChartUnion.pullToExtension_eq_spanIn_image hHv hD.2.2.1 (fun a ha => HomogeneousChartUnion.algebraMap_mem_radiusTorsorChart ha) hRB
    (pullback D.H.F.X D.H.F.π)
  have hR₀X : R₀ ∈ D.H.F.X := hD.2.2.1 hR₀
  refine ⟨R₀, hR₀X, hdom.1, ?_⟩
  rw [hπR1, he, TranscendenceDegree.pullback_eq_of_eq_spanIn hHv hR₀X ⟨{m₁}, (hD.2.2.2.2.2.2.2 R₀ hR₀).1⟩]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.exists_common_generization_le_ambientPoint {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {R : Subalgebra Λ P.K'} (hR : IsLocalSubalgebra R) {Ra Rb : Subalgebra Λ D.S.KY}
    (ha : Ra ∈ D.S.FY.X) (hb : Rb ∈ D.S.FY.X) (haY : Ra ≤ P.ηY) (hbY : Rb ≤ P.ηY)
    (hma : ∀ y : P.ηY, (y : D.S.KY) ∈ Ra → P.ρY y ∈ R) (hmb : ∀ y : P.ηY, (y : D.S.KY) ∈ Rb → P.ρY y ∈ R) :
    ∃ L ∈ D.S.FY.X, Ra ≤ L ∧ Rb ≤ L ∧ ∃ _ : L ≤ P.ηY, ∀ y : P.ηY, (y : D.S.KY) ∈ L → P.ρY y ∈ R := by
  haveI := AwayLocalization.isLocalRing_of_isLocalSubalgebra hR
  let Q : Subalgebra Λ D.S.KY := (R.comap P.ρY).map P.ηY.val
  have hQ : Q ≤ P.ηY := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hρQ : ∀ q : Q, P.ρY (Subalgebra.inclusion hQ q) ∈ R := by
    rintro ⟨_, z, hz, rfl⟩; exact hz
  let ψ : Q →ₐ[Λ] R := (P.ρY.comp (Subalgebra.inclusion hQ)).codRestrict R hρQ
  let I : Ideal Q := (IsLocalRing.maximalIdeal R).comap ψ
  have hI : I.IsPrime := Ideal.comap_isPrime _ _
  have haQ : Ra ≤ Q := fun y hy => ⟨⟨y, haY hy⟩, hma ⟨y, haY hy⟩ hy, rfl⟩
  have hbQ : Rb ≤ Q := fun y hy => ⟨⟨y, hbY hy⟩, hmb ⟨y, hbY hy⟩ hy, rfl⟩
  have e := localizationAt_comap_eq_of_isNormalVariety D.S.FY.var I ha hb haQ hbQ
  have hLa : localizationAt Ra (I.comap (Subalgebra.inclusion haQ)) ∈ D.S.FY.X :=
    (((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ).gen D.S.FY.var ha).1 ⟨_, inferInstance, rfl⟩).1
  have hQQ : localizationAt Q I ≤ Q := by
    unfold localizationAt
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hx
    · have hu : IsUnit (ψ b) := by
        by_contra h; exact hb (by rw [Ideal.mem_comap]; exact (IsLocalRing.mem_maximalIdeal _).2 h)
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have hv' : P.ρY (Subalgebra.inclusion hQ b) * (v : P.K') = 1 := congrArg Subtype.val hv
      have hne : P.ρY (Subalgebra.inclusion hQ b) ≠ 0 := left_ne_zero_of_mul_eq_one hv'
      have hbu : IsUnitIn P.ηY (b : D.S.KY) := by
        by_contra h; exact hne ((P.ρYker _).2 h)
      refine ⟨⟨(b : D.S.KY)⁻¹, hbu.2.2⟩, ?_, rfl⟩
      show P.ρY ⟨(b : D.S.KY)⁻¹, hbu.2.2⟩ ∈ R
      have hinv : (⟨(b : D.S.KY)⁻¹, hbu.2.2⟩ : P.ηY) * Subalgebra.inclusion hQ b = 1 :=
        Subtype.ext (by show (b : D.S.KY)⁻¹ * (b : D.S.KY) = 1; exact inv_mul_cancel₀ hbu.2.1)
      have h1 : P.ρY ⟨(b : D.S.KY)⁻¹, hbu.2.2⟩ * P.ρY (Subalgebra.inclusion hQ b) = 1 := by
        rw [← map_mul, hinv, map_one]
      rw [eq_inv_of_mul_eq_one_left h1, ← eq_inv_of_mul_eq_one_right hv']
      exact v.2
  have hdom := dominates_localizationAt_comap I haQ
  refine ⟨_, hLa, fun y hy => Algebra.subset_adjoin (Or.inl hy), ?_, fun y hy => hQ (hQQ (hdom.1 hy)), ?_⟩
  · rw [e]; exact fun y hy => Algebra.subset_adjoin (Or.inl hy)
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hQQ (hdom.1 hy)
    have : z = y := Subtype.ext hzy
    rw [← this]; exact hz

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates
