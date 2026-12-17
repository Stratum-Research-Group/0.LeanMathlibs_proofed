import Desingularization.LogResolution.StableChartRefinement.DynamicsBallAndTransport
import Desingularization.LogResolution.StableChartRefinement.MonomialZPow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem specialisationChartExists_of_dynamicsBallEqUnitBall (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hT : SpecialisationExists (X := X) (Y := Y)) (hG : GenericSpecialisationPreservesNorms (X := X) (Y := Y))
    (hC : PushDownChartExists (X := X) (Y := Y)) (hB : DynamicsBallEqUnitBall (X := X) (Y := Y)) : SpecialisationChartExists (X := X) (Y := Y) := by
  classical
  intro Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hBig hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ C₂' A₂' hA₂ hC₂ hP hX hH1 hH2
  obtain ⟨H₀, H₁, hR, hEq⟩ := hC Z j hj hBig hc hΩ hk hIF hVF hGK A₂ C₂' A₂' hA₂ hC₂ hP hX hH1 hH2
  obtain ⟨H₂, hball⟩ := hB Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hBig hc hΩ hk hIF hTp hGc1 hGc2 H₀ hR
  obtain ⟨c, hc'⟩ := hG Z j hj hBig hc hΩ hk (H₁ ∪ H₂)
  obtain ⟨ϑ, hϑ⟩ := hT Z j hj hBig hc hΩ hk c
  have hgood := hc' ϑ hϑ
  have g1 : ∀ h ∈ H₁, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hgood h (Finset.mem_union_left _ hh)
  have g2 : ∀ h ∈ H₂, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hgood h (Finset.mem_union_right _ hh)
  obtain ⟨C', hCR, hx, q1, q2, q3, q4⟩ := hEq c ϑ hϑ g1
  obtain ⟨⟨S', hS', -, -, hinv⟩, -⟩ := hLF _ _ C' hCR.2.2.2
  have hA : ∀ f ∈ A₂', f ∈ S' := fun f hf => by rw [← SetLike.mem_coe, hS']; exact q1 f hf
  have hcen : ∀ f ∈ centerLocalization (normValuation Ω) A₂', f ∈ S' := by
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    rw [div_eq_mul_inv]
    exact mul_mem (hA g hg) (hinv h (hA h hh) (by simpa using h1))
  have hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R := fun f hf => by
    rw [← hS']; exact hcen f (by rw [← hP.2.1]; exact hP.2.2.2.2.2.2 hf)
  have hv : ∀ i, allGaussVars Z i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R := fun i => by
    rw [← hS']; exact hcen _ (by rw [← hP.2.1]; exact hP.2.2.1.1 (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨i, rfl⟩)))
  have hR2 : ∀ f ∈ C₂'.R, f ∈ S' := fun f hf => hcen f (by rw [← hP.2.1]; exact hf)
  have hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1 := fun i =>
    MonomialPowers.exists_zpow_div_mem_of_isMonomial C₂' C' S' hS' hinv hR2 q4 (hP.2.2.2.1 i)
  have hxv : ∀ i, ∃ e : Fin C'.r → ℤ, allGaussVars Z i / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
      ‖allGaussVars Z i / ∏ l, C'.x l ^ e l‖ = 1 := fun i =>
    MonomialPowers.exists_zpow_div_mem_of_isMonomial C₂' C' S' hS' hinv hR2 q4 (hP.2.2.2.2.1 i)
  exact ⟨c, ϑ, hϑ, C', hCR.2, q1, q2, q3, q4, hball c ϑ hϑ g2 C' hCR hx hC2 hv hx2 hxv⟩

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
