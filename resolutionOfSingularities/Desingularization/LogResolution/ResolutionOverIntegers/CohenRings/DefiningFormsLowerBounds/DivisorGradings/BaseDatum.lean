import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum
universe u

class HasBaseDatum (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop where
  ex : ∃ (p : ℕ) (_ : Fact p.Prime) (κ : Type u) (_ : Field κ) (_ : CharP κ p) (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ

theorem HasBaseDatum.of_frobeniusLiftBase {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (h : FrobeniusLiftBase Λ p κ red s t φ) : HasBaseDatum Λ :=
  ⟨⟨p, inferInstance, κ, inferInstance, inferInstance, red, e, m, s, t, φ, h⟩⟩

theorem finiteNormalization_of_frobeniusLiftBase {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (h : FrobeniusLiftBase Λ p κ red s t φ) : FiniteNormalization Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ h

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [HasBaseDatum Λ]

theorem chartAxioms : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ h

theorem gradingProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ h

theorem varietyProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ h

theorem normalizationFinite : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ h (finiteNormalization_of_frobeniusLiftBase h)

theorem normalizationInvariant : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ h (finiteNormalization_of_frobeniusLiftBase h)

theorem idealSheafProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ h

theorem normalizedBlowupProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ h (finiteNormalization_of_frobeniusLiftBase h)

theorem normalizedBlowupCalculus : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ h (finiteNormalization_of_frobeniusLiftBase h)

theorem krullDomainProperty : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.KrullDomainProperty Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ h

theorem modelProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ h (finiteNormalization_of_frobeniusLiftBase h)

theorem normalizedBlowupIsVariety : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ h (finiteNormalization_of_frobeniusLiftBase h)

theorem normalizedBlowupIntegrallyClosed : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIntegrallyClosed Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIntegrallyClosed Λ h

theorem frameOfHomogeneousOpen : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.FrameOfHomogeneousOpen Λ := by
  obtain ⟨p, _, κ, _, _, red, e, m, s, t, φ, h⟩ := HasBaseDatum.ex (Λ := Λ)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfHomogeneousOpen Λ h (finiteNormalization_of_frobeniusLiftBase h)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum
