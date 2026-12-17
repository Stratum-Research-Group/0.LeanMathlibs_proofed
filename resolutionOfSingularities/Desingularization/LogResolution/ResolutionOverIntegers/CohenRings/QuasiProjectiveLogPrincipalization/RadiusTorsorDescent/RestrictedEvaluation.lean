import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallIndependentOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedModIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemma
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RestrictedEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TorusTwistLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RestrictedEvaluation end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RestrictedEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals

namespace RestrictedEvaluation

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RestrictedEvaluation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {mm : ℕ} {tt : Fin mm → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RestrictedEvaluation.dominates_localizationAt_ker {A A' : Subalgebra Λ K} (hAA : A ≤ A') {C : Type u} [CommRing C] [IsDomain C] (θ : A' →+* C)
    (ψ : A →+* C) (hθψ : ∀ a : A, θ (Subalgebra.inclusion hAA a) = ψ a) :
    Dominates (localizationAt A' (RingHom.ker θ)) (localizationAt A (RingHom.ker ψ)) := by
  have hp := RingHom.ker_isPrime ψ
  have hp' := RingHom.ker_isPrime θ
  have hle : localizationAt A (RingHom.ker ψ) ≤ localizationAt A' (RingHom.ker θ) := by
    unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (hAA hx))
    · refine Algebra.subset_adjoin (Or.inr ⟨Subalgebra.inclusion hAA b, ?_, rfl⟩)
      rw [RingHom.mem_ker, hθψ]
      exact fun h => hb (RingHom.mem_ker.2 h)
  refine ⟨hle, ?_⟩
  rintro f ⟨hf, hfu⟩
  refine ⟨hle hf, ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hp).1 hf
  have hb0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb
  have ha : a ∈ RingHom.ker ψ := by
    by_contra ha
    apply hfu
    have ha0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem ha
    refine ⟨hf, div_ne_zero ha0 hb0, ?_⟩
    rw [inv_div]
    exact (NormalizedBlowupLocalization.mem_localizationAt_iff hp).2 ⟨b, a, ha, rfl⟩
  rintro ⟨-, hf0, hinv⟩
  obtain ⟨a', b', hb', he⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hp').1 hinv
  have hb0' := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb'
  have hK : (a : K) * a' = (b : K) * b' := by
    have := mul_inv_cancel₀ hf0
    rw [he] at this
    field_simp at this
    linear_combination this
  have hA' : Subalgebra.inclusion hAA a * a' = Subalgebra.inclusion hAA b * b' :=
    Subtype.ext (by simpa using hK)
  have h3 := congrArg θ hA'
  rw [map_mul, map_mul, hθψ, hθψ, RingHom.mem_ker.1 ha, zero_mul] at h3
  exact mul_ne_zero (fun h => hb (RingHom.mem_ker.2 h)) (fun h => hb' (RingHom.mem_ker.2 h)) h3.symm

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {mm : ℕ} {tt : Fin mm → Λ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {eb : ℕ} {sb : Fin eb → Λ} {φb : Λ →+* Λ}
variable {Vp : PerfectCompleteValuation p O}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RestrictedEvaluation.restrictEval (Q : UntiltPoint Vp Λ K tt) (A : Subalgebra Λ K) (hAQ : A ≤ Q.R) : A →+* UntiltField Vp Q.ξ :=
  Q.η.comp (Subalgebra.inclusion hAQ).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RestrictedEvaluation.localizationAt_ker_restrictEval_le_support (Q : UntiltPoint Vp Λ K tt) (A : Subalgebra Λ K) (hAQ : A ≤ Q.R) :
    localizationAt A (RingHom.ker (restrictEval Q A hAQ)) ≤ Q.R := by
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hAQ hx
  · have hne : Q.η ⟨b, hAQ b.2⟩ ≠ 0 := fun h => hb (RingHom.mem_ker.2 h)
    exact (not_not.1 ((not_congr (Q.ker ⟨b, hAQ b.2⟩)).1 hne)).2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RestrictedEvaluation.apply_eq_eval_of_mem_localizationAt (Q : UntiltPoint Vp Λ K tt) [IsDomain (UntiltRing Vp Q.ξ)] {A A' : Subalgebra Λ K} (hAA : A ≤ A') (hAQ : A ≤ Q.R)
    (θ : A' →+* UntiltField Vp Q.ξ) (hθψ : ∀ a : A, θ (Subalgebra.inclusion hAA a) = Q.η ⟨a, hAQ a.2⟩) {a : K}
    (ha' : a ∈ A') (ha : a ∈ localizationAt A (RingHom.ker (restrictEval Q A hAQ))) (haQ : a ∈ Q.R) :
    θ ⟨a, ha'⟩ = Q.η ⟨a, haQ⟩ := by
  obtain ⟨x, b, hb, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff (RingHom.ker_isPrime _)).1 ha
  have hb0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb
  have hψb : Q.η ⟨b, hAQ b.2⟩ ≠ 0 := fun h => hb (RingHom.mem_ker.2 h)
  have e1 : (⟨(x : K) / b, ha'⟩ : A') * Subalgebra.inclusion hAA b = Subalgebra.inclusion hAA x :=
    Subtype.ext (by simp [div_mul_cancel₀ _ hb0])
  have e2 : (⟨(x : K) / b, haQ⟩ : Q.R) * ⟨b, hAQ b.2⟩ = ⟨x, hAQ x.2⟩ :=
    Subtype.ext (by simp [div_mul_cancel₀ _ hb0])
  have h1 := congrArg θ e1
  rw [map_mul, hθψ, hθψ] at h1
  have h2 := congrArg Q.η e2
  rw [map_mul] at h2
  exact mul_right_cancel₀ hψb (h1.trans h2.symm)

end

end RestrictedEvaluation

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
