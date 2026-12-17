import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorExistence
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProductAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.CountableTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalTorusFrameDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsCenterInDescent (hD : FrobeniusLiftBase Λ p κ red sb tb φb) (hFN : FiniteNormalization Λ) : TorusFrameHypotheses.ExistsCenterInDescent Λ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ V₁ O' w₂ w hr hP hT hDm _ hO'V hO'i hw₂ hc hres
  have hB := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hD hFN
  have hPt := BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hD
  obtain ⟨⟨Wp, hWp, hV₁W⟩, -, -, -, -⟩ := hDm
  obtain ⟨R₀, hR₀, hc₀⟩ := hc
  have hO'W : IsOpenSubspace O' Wp := ⟨hO'V.1.trans hV₁W.1, hO'V.2⟩
  have H : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.TorsorDescentHypotheses F F.X F.X F.π unitIdeal r₀ T F₂ Wp O' :=
    ⟨(ModelProperties.isBlowupModel_space_and_isAdmissibleIdeal_boundaryIdeal (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hD hFN) F).1, ToricResolution.StarShape.isOpenSubspace_self F.var, ⟨_, hV.top F.var⟩, F.inv, hr,
      Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower.radiusTorsorHypotheses_of_isPrincipalAt (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) hV F hP, hT, hWp, hO'W, ⟨R₀, hR₀⟩, hO'i⟩
  have hq := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.weightIdealProduct_isAdmissibleIdeal hB hV (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) hM H
  have hvar : IsNormalVariety O' := hV.openVar K₂ O' Wp (hM.var hWp).1 hO'W ⟨R₀, hR₀⟩
  obtain ⟨⟨hw₂X, hw₂1, -⟩, -⟩ := hw₂
  have hWiff := (hM.var hWp).2.2.2.2.2 w₂.R
  obtain ⟨hw₂W, hw₂p⟩ := hWiff.2 ⟨hw₂X, hw₂1⟩
  obtain ⟨A, -, hR₀A, hAO⟩ := hO'W.2 R₀ hR₀
  have hAw : A ≤ w₂.R := (ToricResolution.SimplicialReduction.le_of_mem_spec hR₀A).trans hc₀.1
  obtain ⟨R', hR'A, hdR'⟩ := (hB.centre (hPt.loc w₂) hAw).exists
  have hR'W : R' ∈ Wp := hO'W.1 (hAO hR'A)
  have heq : R' = w₂.R := hV.dom_eq (hM.var hWp).1 hR'W hw₂W (hPt.loc w₂) hdR' ⟨le_rfl, subset_rfl⟩
  have hw₂O : w₂.R ∈ O' := heq ▸ hAO hR'A
  have h1 : (1 : K₂) ∈ weightIdealProduct F₂.G r₀ w₂.R := by
    obtain ⟨-, n, hn⟩ := hq.2.2 w₂.R hw₂O hw₂p
    rw [one_pow] at hn
    obtain ⟨A₁, hA₁, hRA₁, hA₁O⟩ := (ToricResolution.StarShape.isOpenSubspace_self hvar).2 w₂.R hw₂O
    obtain ⟨S, -, -, -, hS⟩ := hq.1 A₁ hA₁ hA₁O
    rw [hS w₂.R hRA₁] at hn ⊢
    unfold spanIn at hn ⊢
    rwa [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self] at hn
  obtain ⟨R₃, ⟨hR₃, hc₃⟩, -⟩ := ((BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hD hFN) K₂ (j + 1) F₂ O' (weightIdealProduct F₂.G r₀) hvar hO'i hq.1 hq.2.1).2.2.2.2 w₂
    ⟨R₀, hR₀, hc₀⟩ ⟨w₂.R, hw₂O, rfl, h1⟩
  exact ⟨comapBase R₃, ⟨R₃, hR₃, rfl⟩, ToricExtensionTube.isCentredAt_of_dominates ⟨le_rfl, subset_rfl⟩ hres hc₃⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
