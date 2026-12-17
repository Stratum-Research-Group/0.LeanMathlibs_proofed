import Desingularization.LogResolution.HahnFieldEmbeddings.SecondChartRestrictionOfNear
import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.SecondChartExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.CenterSubalgebra

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_secondChart_algHom_near_extending (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (π₀ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₀ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₀)
    (hπ₀ϑ2 : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₂ : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) ∈ X.C₂.R → (f : Ω) = f₂ → π₀ f₂ = ϑ f)
    (A₂ : Subalgebra k Ω) (hA₂K : A₂ ≤ K.toSubalgebra) (hA₂ : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂)
    (T : Subalgebra k Ω) (Γ : T →ₐ[k] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hA₂T : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ A₂ → Z.Qb f ∈ T)
    (hΓA₂ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T), (f : Ω) ∈ A₂ → ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1) :
    ∃ Λ : X.C₂.R →ₐ[k] Ω, (∀ f : X.C₂.R, ‖Λ f - π₀ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f)‖ < 1) ∧
      ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T) (hR : (f : Ω) ∈ X.C₂.R), Λ ⟨f, hR⟩ = Γ ⟨_, hf⟩ := by
  have hKL : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
  have hAL : A₂ ≤ (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubalgebra := fun f hf => hKL (hA₂K hf)
  let q : A₂ →ₐ[k] Ω := Z.Qb.comp (Subalgebra.inclusion hAL)
  have hq : ∀ f : A₂, q f ∈ T := fun f => hA₂T ⟨f, hAL f.2⟩ f.2
  let φ : A₂ →ₐ[k] Ω := Γ.comp (q.codRestrict T hq)
  have hφ : ∀ f : A₂, φ f = Γ ⟨Z.Qb ⟨f, hAL f.2⟩, hA₂T ⟨f, hAL f.2⟩ f.2⟩ := fun f => rfl
  have hRc : centerSubalgebra (normValuation Ω) A₂ ≤ X.C₂.R := fun f hf => by
    show f ∈ (X.C₂.R : Set Ω)
    rw [hA₂]
    exact hf
  have hcR : X.C₂.R ≤ centerSubalgebra (normValuation Ω) A₂ := fun f hf => by
    have h' : f ∈ (X.C₂.R : Set Ω) := hf
    rw [hA₂] at h'
    exact h'
  have hAR : ∀ f ∈ A₂, f ∈ X.C₂.R := fun f hf => hRc ⟨f, hf, 1, one_mem _, by simp, by simp⟩
  let π₁ : centerSubalgebra (normValuation Ω) A₂ →ₐ[k] Ω :=
    π₀.comp (Subalgebra.inclusion (hRc.trans (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a)))
  have hπ₁ : ∀ f, ‖π₁ f‖ ≤ 1 := fun f => (hπ₀.1 _).1
  have hφπ : ∀ f : A₂, ‖φ f - π₁ (Subalgebra.inclusion (CenterSubalgebra.le_centerSubalgebra A₂) f)‖ < 1 := by
    intro f
    rw [hφ f]
    have e : π₁ (Subalgebra.inclusion (CenterSubalgebra.le_centerSubalgebra A₂) f) = ϑ ⟨f, hAL f.2⟩ :=
      hπ₀ϑ2 ⟨f, hAL f.2⟩ _ (hAR f f.2) rfl
    rw [e]
    exact hΓA₂ ⟨f, hAL f.2⟩ _ f.2
  obtain ⟨φ', hφ'1, hφ'2⟩ := PulledPointFunction.exists_extend_centerSubalgebra_near π₁ hπ₁ φ hφπ
  refine ⟨φ'.comp (Subalgebra.inclusion hcR), fun f => ?_, fun f hf hR => ?_⟩
  · exact hφ'2 _
  · obtain ⟨g, h, h1, e⟩ := PulledPointFunction.exists_eq_div_of_mem_centerSubalgebra (hcR hR)
    have hn : ‖φ h‖ = 1 := PulledPointFunction.norm_apply_eq_one_of_norm_sub_lt_one π₁ hπ₁ φ hφπ h1
    have h0 : φ h ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one hn
    have hh0 : (h : Ω) ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one h1
    have e1 : (φ'.comp (Subalgebra.inclusion hcR)) ⟨f, hR⟩ * φ h = φ g := by
      rw [← hφ'1 h, ← hφ'1 g, AlgHom.comp_apply, ← map_mul]
      congr 1
      apply Subtype.ext
      show (f : Ω) * (h : Ω) = (g : Ω)
      rw [e, div_mul_cancel₀ _ hh0]
    have e2 : Γ ⟨_, hf⟩ * φ h = φ g := by
      rw [hφ h, hφ g, ← map_mul]
      congr 1
      apply Subtype.ext
      show Z.Qb f * Z.Qb ⟨h, hAL h.2⟩ = Z.Qb ⟨g, hAL g.2⟩
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      show (f : Ω) * (h : Ω) = (g : Ω)
      rw [e, div_mul_cancel₀ _ hh0]
    exact mul_right_cancel₀ h0 (e1.trans e2.symm)

end
end Desingularization.LogResolution.AdditiveWords.SecondChartExtension
