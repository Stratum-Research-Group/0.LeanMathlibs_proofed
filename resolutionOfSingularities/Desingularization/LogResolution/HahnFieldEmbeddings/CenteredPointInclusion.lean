import Desingularization.LogResolution.HahnFieldEmbeddings.LocalHenselizationMembership
import Desingularization.LogResolution.StableChartRefinement.RestrictedPointAdmissibility
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isCentredPoint_apply_inclusion_eq (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (π : S →ₐ[k] Ω)
    (Q1 : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP1 : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → Q1 f = π z)
    (h : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hcomp : π₂.comp (Subalgebra.inclusion h) = Q1) (r : X.C₂.R) :
    π₂ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) r) = π (Subalgebra.inclusion hC2S r) := by
  obtain ⟨b, hb, hbm, hrb⟩ := (X.h₂ true).le.1.2 r r.2
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  let bR : centerSubalgebraSupAdjoin X.C₁ a := ⟨b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hb⟩
  let rbR : centerSubalgebraSupAdjoin X.C₁ a := ⟨r * b, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hrb⟩
  have hQ : ∀ x : centerSubalgebraSupAdjoin X.C₁ a, π₂ (Subalgebra.inclusion h x) = Q1 x := fun x => by
    rw [← hcomp]; rfl
  have e1 : Subalgebra.inclusion h rbR =
      Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) r * Subalgebra.inclusion h bR := Subtype.ext rfl
  have hbS : b ∈ S := hC2S (h12 hb)
  have e2 : (⟨r * b, hC2S (h12 hrb)⟩ : S) = Subalgebra.inclusion hC2S r * ⟨b, hbS⟩ := Subtype.ext rfl
  have k1 : π₂ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) r) * Q1 bR = π (Subalgebra.inclusion hC2S r) * Q1 bR := by
    rw [← hQ bR, ← map_mul, ← e1, hQ, hP1 rbR ⟨r * b, hC2S (h12 hrb)⟩ rfl, e2, map_mul, hQ bR, hP1 bR ⟨b, hbS⟩ rfl]
  have hb0 : Q1 bR ≠ 0 := by
    rw [← hQ bR]
    have hn := MonomialElements.norm_point_eq_of_isMonomial (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) π₂ hπ₂ (Subalgebra.inclusion h bR) hbm
    intro h0
    rw [h0, norm_zero] at hn
    exact LocalHenselizationCharts.ne_zero_of_isMonomial X.C₂ hbm (norm_eq_zero.1 hn.symm)
  exact mul_right_cancel₀ hb0 k1

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords
