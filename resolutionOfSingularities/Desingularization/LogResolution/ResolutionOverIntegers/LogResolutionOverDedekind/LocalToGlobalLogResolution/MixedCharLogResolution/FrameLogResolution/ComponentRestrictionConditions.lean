import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueSubalgebraNormality
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PointOverResidueOfIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ResidueImageNormalOverBoundary : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F → ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH),
    IsResidueMap O ρ → ∀ R ∈ W, R ≤ O → (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R → IsNormal (residueSubalgebra O ρ R)

def PullbackAlongIsCoherentCosupported : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F → ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH),
    IsResidueMap O ρ → ∀ FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0, IsComponentFrame F W O ρ FH →
    ∀ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsCoherentIdeal F.X J → IsCosupportedIn F.X J F.π →
      IsCoherentIdeal FH.X (pullbackAlong W O ρ (pullback F.X J)) ∧ IsCosupportedIn FH.X (pullbackAlong W O ρ (pullback F.X J)) FH.π

def TraceDivisorsSncOverBoundary : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH),
    IsResidueMap O ρ → ∀ FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0, IsComponentFrame F W O ρ FH →
  ∀ V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsOpenSubspace V W →
    (∀ R ∈ V, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) → (∀ R ∈ V, IsPrincipalAt (pullback F.X F.π) R) →
    ∀ S ∈ componentPart O ρ V, (1 : KH) ∉ pullback FH.X FH.π S → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback FH.X FH.π) (traceDivisors F D O ρ) S

variable {p}

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem localSeminorm_ext {w₁ w₂ : LocalSeminorm k K} (hR : w₁.R = w₂.R) (hv : w₁.v = w₂.v) : w₁ = w₂ := by
  cases w₁; cases w₂; cases hR; cases hv; rfl

theorem eq_of_pointOverResidue (hρ : IsResidueMap O ρ) (hO : IsValuationSubalgebra O) {X : PointSpace k K} (hX : IsNormalVariety X) {w' : LocalSeminorm k KH}
    (hl' : IsLocalSubalgebra w'.R) {w₁ w₂ : LocalSeminorm k K} (h₁ : w₁.R ∈ X) (h₂ : w₂.R ∈ X) (o₁ : PointOverResidue O ρ w₁ w')
    (o₂ : PointOverResidue O ρ w₂ w') : w₁ = w₂ := by
  obtain ⟨l₁, e₁, v₁⟩ := o₁
  obtain ⟨l₂, e₂, v₂⟩ := o₂
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra hl'
  obtain ⟨V, hV, hVd⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.exists_valuation_subalgebra_dominates w'.R
  have a₁ : residueSubalgebra O ρ w₁.R = w'.R := e₁.symm
  have a₂ : residueSubalgebra O ρ w₂.R = w'.R := e₂.symm
  have hRR : w₁.R = w₂.R := le_antisymm
    (le_of_residueSubalgebra_le_of_dominates hρ hO hX h₁ h₂ l₁ l₂ (isLocalSubalgebra_of_mem hX h₂) hV (a₁ ▸ hVd.1) (a₂ ▸ hVd))
    (le_of_residueSubalgebra_le_of_dominates hρ hO hX h₂ h₁ l₂ l₁ (isLocalSubalgebra_of_mem hX h₁) hV (a₂ ▸ hVd.1) (a₁ ▸ hVd))
  refine localSeminorm_ext hRR (funext fun x => ?_)
  by_cases hx : x ∈ w₁.R
  · have hx2 : x ∈ w₂.R := hRR ▸ hx
    rw [v₁ ⟨x, l₁ hx⟩ hx, v₂ ⟨x, l₂ hx2⟩ hx2]
  · have hx2 : x ∉ w₂.R := hRR ▸ hx
    rw [w₁.junk x hx, w₂.junk x hx2]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
