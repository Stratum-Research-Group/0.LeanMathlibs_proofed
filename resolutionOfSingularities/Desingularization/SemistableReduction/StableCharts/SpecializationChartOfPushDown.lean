import Desingularization.SemistableReduction.StableCharts.NormPreservingSpecialization
import Desingularization.SemistableReduction.StableCharts.MonomialQuotientsInLocalHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem existsSpecializationChart_of_existsChartPushDown (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hT : ExistsSpecialization (X := X) (Y := Y)) (hG : ExistsSpecializationPreservingNorms (X := X) (Y := Y))
    (hC : ExistsChartPushDown (X := X) (Y := Y)) (hB : UnitBallEqLocalHenselization (X := X) (Y := Y)) : ExistsSpecializationChart (X := X) (Y := Y) := by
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
  obtain ⟨⟨S', hS', -, -, hinv⟩, -⟩ := hLF _ C'
  have hA : ∀ f ∈ A₂', f ∈ S' := fun f hf => by rw [← SetLike.mem_coe, hS']; exact q1 f hf
  have hcen : ∀ f ∈ localizationSetAtCenter (normValuation Ω) A₂', f ∈ S' := by
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    rw [div_eq_mul_inv]
    exact mul_mem (hA g hg) (hinv h (hA h hh) (by simpa using h1))
  have hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R := fun f hf => by
    rw [← hS']; exact hcen f (by rw [← hP.2.1]; exact hP.2.2.2.2.2.2 hf)
  have hv : ∀ i, parameterAndGaussVariables Z i ∈ localHenselization (normValuation Ω) C'.R := fun i => by
    rw [← hS']; exact hcen _ (by rw [← hP.2.1]; exact hP.2.2.1.1 (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨i, rfl⟩)))
  have hR2 : ∀ f ∈ C₂'.R, f ∈ S' := fun f hf => hcen f (by rw [← hP.2.1]; exact hf)
  have hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1 := fun i =>
    MonomialDivision.exists_div_monomial_mem_localHenselization_of_isMonomial C₂' C' S' hS' hinv hR2 q4 (hP.2.2.2.1 i)
  have hxv : ∀ i, ∃ e : Fin C'.r → ℤ, parameterAndGaussVariables Z i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖parameterAndGaussVariables Z i / ∏ l, C'.x l ^ e l‖ = 1 := fun i =>
    MonomialDivision.exists_div_monomial_mem_localHenselization_of_isMonomial C₂' C' S' hS' hinv hR2 q4 (hP.2.2.2.2.1 i)
  exact ⟨c, ϑ, hϑ, C', q1, q2, q3, q4, hball c ϑ hϑ g2 C' hCR hx hC2 hv hx2 hxv⟩

end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
