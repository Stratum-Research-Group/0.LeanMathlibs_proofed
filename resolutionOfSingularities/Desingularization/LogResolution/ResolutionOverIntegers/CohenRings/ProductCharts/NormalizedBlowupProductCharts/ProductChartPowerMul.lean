import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ContractionOfChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UniformizerPowerHypothesis
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace BallRepresentatives.RestrictedVariables.ContractionDescent

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.exists_pow_mul_eq_eval_of_mem_productChart {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}
    (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (h : K)
    (Qh : MvPolynomial (Fin N) A) (hQh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.evalAt ι β (MvPolynomial.map A.val.toRingHom Qh) = h) :
    ∀ x ∈ productChart ι β A h, ∃ (n : ℕ) (Q : MvPolynomial (Fin N) A), (h ≠ 0 ∨ n = 0) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.evalAt ι β (MvPolynomial.map A.val.toRingHom Q) = h ^ n * x := by
  classical
  intro x hx
  unfold productChart at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨a, ha, rfl⟩ | ⟨b, rfl⟩) | hx
    · exact ⟨0, MvPolynomial.C ⟨a, ha⟩, Or.inr rfl, by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.evalAt]⟩
    · exact ⟨0, MvPolynomial.X b, Or.inr rfl, by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.evalAt]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      by_cases h0 : h = 0
      · exact ⟨0, 0, Or.inr rfl, by simp [h0]⟩
      · exact ⟨1, 1, Or.inl h0, by rw [map_one, map_one, pow_one, mul_inv_cancel₀ h0]⟩
  | algebraMap r =>
    exact ⟨0, MvPolynomial.C (algebraMap k A r), Or.inr rfl, by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.evalAt]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n1, Q1, o1, e1⟩ := hx
    obtain ⟨n2, Q2, o2, e2⟩ := hy
    refine ⟨n1 + n2, Qh ^ n2 * Q1 + Qh ^ n1 * Q2, ?_, ?_⟩
    · rcases o1 with o | o
      · exact Or.inl o
      rcases o2 with o' | o'
      · exact Or.inl o'
      exact Or.inr (by omega)
    · simp only [map_add, map_mul, map_pow, e1, e2, hQh]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨n1, Q1, o1, e1⟩ := hx
    obtain ⟨n2, Q2, o2, e2⟩ := hy
    refine ⟨n1 + n2, Q1 * Q2, ?_, ?_⟩
    · rcases o1 with o | o
      · exact Or.inl o
      rcases o2 with o' | o'
      · exact Or.inl o'
      exact Or.inr (by omega)
    · simp only [map_mul, e1, e2]; ring

end BallRepresentatives.RestrictedVariables.ContractionDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
