import Desingularization.LogResolution.HahnFieldEmbeddings.SecondChartRestrictionOfNear
import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.SecondChartExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem eq_on_firstChart_of_eq_on_affineModel (Z : GaussExtension Y) (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP₁le : ∀ f, ‖P₁ f‖ ≤ 1)
    (Λ : X.C₂.R →ₐ[k] Ω) (hΛle : ∀ f, ‖Λ f‖ ≤ 1)
    (hA : ∀ (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (_ : (f₀ : Ω) ∈ Z.A₁) (hR : (f₀ : Ω) ∈ X.C₂.R), P₁ f₀ = Λ ⟨f₀, hR⟩)
    (f : centerSubalgebraSupAdjoin X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R) : P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩ := by
  have hC : ∀ x : Ω, x ∈ X.C₁.R ↔ x ∈ centerLocalization (normValuation Ω) Z.A₁ := fun x => by
    rw [← Z.hA₁.2]; rfl
  obtain ⟨g, hg, h, hh, h1, e⟩ := (hC _).1 hf
  have hgC : g ∈ X.C₁.R := (hC _).2 ⟨g, hg, 1, one_mem _, map_one _, by simp⟩
  have hhC : h ∈ X.C₁.R := (hC _).2 ⟨h, hh, 1, one_mem _, map_one _, by simp⟩
  have hiC : h⁻¹ ∈ X.C₁.R := (hC _).2 ⟨1, one_mem _, h, hh, h1, by simp⟩
  have h0 : h ≠ 0 := fun e0 => by rw [e0, map_zero] at h1; exact zero_ne_one h1
  have R1 : X.C₁.R ≤ centerSubalgebraSupAdjoin X.C₁ a := MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  let gR : centerSubalgebraSupAdjoin X.C₁ a := ⟨g, R1 hgC⟩
  let hR : centerSubalgebraSupAdjoin X.C₁ a := ⟨h, R1 hhC⟩
  let iR : centerSubalgebraSupAdjoin X.C₁ a := ⟨h⁻¹, R1 hiC⟩
  have hmul : f * hR = gR := Subtype.ext (by
    show (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have hinv : hR * iR = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  let f2 : X.C₂.R := ⟨f, h12 hf⟩
  let g2 : X.C₂.R := ⟨g, h12 hgC⟩
  let h2 : X.C₂.R := ⟨h, h12 hhC⟩
  have hmul2 : f2 * h2 = g2 := Subtype.ext (by
    show (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have hPg : P₁ gR = Λ g2 := hA gR hg (h12 hgC)
  have hPh : P₁ hR = Λ h2 := hA hR hh (h12 hhC)
  have hPh0 : P₁ hR ≠ 0 := fun e0 => by
    have := congrArg P₁ hinv
    rw [map_mul, map_one, e0, zero_mul] at this
    exact zero_ne_one this
  have e1 : P₁ f * P₁ hR = P₁ gR := by rw [← map_mul, hmul]
  have e2 : Λ f2 * Λ h2 = Λ g2 := by rw [← map_mul, hmul2]
  rw [hPg, hPh] at e1
  rw [hPh] at hPh0
  exact mul_right_cancel₀ hPh0 (e1.trans e2.symm)

end
end Desingularization.LogResolution.AdditiveWords.SecondChartExtension
