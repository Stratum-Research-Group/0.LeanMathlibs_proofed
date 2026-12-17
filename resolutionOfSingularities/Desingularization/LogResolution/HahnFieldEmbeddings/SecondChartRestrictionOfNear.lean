import Desingularization.LogResolution.HahnFieldEmbeddings.NearExtensionOfGaussTuple
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.NearGaussExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem centerSubalgebraAdjoin_apply_ne_zero_of_norm_eq_one {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (φ : centerSubalgebraSupAdjoin C a →ₐ[k] Ω) (f : centerSubalgebraSupAdjoin C a)
    (hf : ‖(f : Ω)‖ = 1) : φ f ≠ 0 :=
  centerSubalgebra_apply_ne_zero_of_norm_eq_one _ φ f hf

theorem isCentredPoint_of_near (C : ValuationChart (normValuation Ω) K) (π₀ π' : centerSubalgebraSupAdjoin C a →ₐ[k] Ω) (hπ₀ : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π₀)
    (Λ : C.R →ₐ[k] Ω) (hR : ∀ f : C.R, π' (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a) f) = Λ f)
    (hΛx : ∀ i, ‖Λ ⟨C.x i, (C.x_mem i).1⟩‖ = ‖C.x i‖) (hc : ∀ f, ‖π' f - π₀ f‖ < 1) :
    IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π' := by
  refine ⟨fun f => ⟨SecondChartExtension.norm_le_one_of_norm_sub_lt_one (hπ₀.1 f).1 (hc f), fun hf => ?_⟩, fun i f hf => ?_⟩
  · have h0 := (hπ₀.1 f).2 hf
    have e : π' f = (π' f - π₀ f) + π₀ f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hc f) h0)
  · have e : f = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a) ⟨C.x i, (C.x_mem i).1⟩ :=
      Subtype.ext hf
    rw [e, hR]
    exact hΛx i

theorem comp_inclusion_eq_of_eq_on_centerRing (X : ChartTower p K a FF ℓA) (π' : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (Λ : X.C₂.R →ₐ[k] Ω) (v : Fin N → Ω)
    (hR : ∀ f : X.C₂.R, π' (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f) = Λ f)
    (ha : ∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → π' f = v i) (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (hP₁ : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R), P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩)
    (hPa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₁ f = v i) :
    π'.comp (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X)) = P₁ := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  refine (SecondChartExtension.centerSubalgebraAdjoin_algHom_ext X.C₁ P₁ (π'.comp (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X))) (fun f hf => ?_)
    (fun i f hf => ?_) (fun f hf => ?_)).symm
  · rw [AlgHom.comp_apply]
    have e : Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) f =
        Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨f, h12 hf⟩ := Subtype.ext rfl
    rw [e, hR, hP₁ f hf]
  · have hf' : ((Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) f : centerSubalgebraSupAdjoin X.C₂ a) : Ω) = a i := by
      rw [Subalgebra.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, hPa i f hf, ha i _ hf']
  · have hf' : ‖((Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) f : centerSubalgebraSupAdjoin X.C₂ a) : Ω)‖ = 1 := by
      rw [Subalgebra.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply]
    exact centerSubalgebraAdjoin_apply_ne_zero_of_norm_eq_one X.C₂ π' _ hf'

end Desingularization.LogResolution.AdditiveWords.NearGaussExtension

namespace Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem isRestrictionSecondChart_of_near (X : ChartTower p K a FF ℓA) (hG : IsGaussTuple (normValuation Ω) K.val a 1) (π₀ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω)
    (hπ₀ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₀) (Λ : X.C₂.R →ₐ[k] Ω)
    (hΛ : ∀ f : X.C₂.R, ‖Λ f - π₀ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f)‖ < 1)
    (hΛx : ∀ i, ‖Λ ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩‖ = ‖X.C₂.x i‖) (v : Fin N → Ω)
    (hv : ∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → ‖v i - π₀ f‖ < 1) (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (hP₁ : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R), P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩)
    (hPa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₁ f = v i) : SecondChartExtension.IsRestrictionSecondChart X P₁ := by
  obtain ⟨π', hR, ha, hc⟩ := NearGaussExtension.exists_extension_near_of_isGaussTuple X.C₂ hG π₀ (fun f => (hπ₀.1 f).1) Λ hΛ v hv
  exact ⟨SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X, π', NearGaussExtension.isCentredPoint_of_near X.C₂ π₀ π' hπ₀ Λ hR hΛx hc,
    NearGaussExtension.comp_inclusion_eq_of_eq_on_centerRing X π' Λ v hR ha P₁ hP₁ hPa⟩

end Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
