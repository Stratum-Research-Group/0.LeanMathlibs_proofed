import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormPreservingSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialUnitQuotient
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem existsSpecializedChart_of_domainEqUnitBall (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hT : ExistsSpecialization (X := X) (Y := Y)) (hG : ExistsNormPreservingSpecialization (X := X) (Y := Y))
    (hC : ExistsChartAtCenterOfImage (X := X) (Y := Y)) (hB : DomainEqUnitBallOfHenselization (X := X) (Y := Y)) : ExistsSpecializedChart (X := X) (Y := Y) := by
  classical
  intro Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hBig hc hΩ hk hIF hTp hGc1 hGc2 hVF A₂ C₂' A₂' hA₂ hC₂ hP hX hX0 hH1 hH2
  obtain ⟨H₀, H₁, hR, hmain⟩ := hC Z j hj hBig hc hΩ hk hIF hVF hGK A₂ C₂' A₂' hA₂ hC₂ hP hX hX0 hH1 hH2
  obtain ⟨H₂, hball⟩ := hB Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hBig hc hΩ hk hIF hTp hGc1 hGc2 H₀ hR
  obtain ⟨c, hc1, hc2, hc'⟩ := hG Z j hj hBig hc hΩ hk (H₁ ∪ H₂)
  obtain ⟨ϑ, hϑ⟩ := hT Z j hj hBig hc hΩ hk c hc1 hc2
  have hgood := hc' ϑ hϑ
  have g1 : ∀ h ∈ H₁, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hgood h (Finset.mem_union_left _ hh)
  have g2 : ∀ h ∈ H₂, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hgood h (Finset.mem_union_right _ hh)
  obtain ⟨C', hCR, hx, q1, qa, qb, qc, q3, q4⟩ := hmain c ϑ hϑ g1
  obtain ⟨⟨S', hS', -, -, hinv⟩, -⟩ := hLF _ C'
  have hA : ∀ f ∈ A₂', f ∈ S' := fun f hf => by rw [← SetLike.mem_coe, hS']; exact q1 f hf
  have hcen : ∀ f ∈ localizationAtCenter (normValuation Ω) A₂', f ∈ S' := by
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    rw [div_eq_mul_inv]
    exact mul_mem (hA g hg) (hinv h (hA h hh) (by simpa using h1))
  have hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R := fun f hf => by
    rw [← hS']; exact hcen f (by rw [← hP.2.1]; exact hP.2.2.2.2.2.2 hf)
  have hv : ∀ i, allVars Z i ∈ localHenselization (normValuation Ω) C'.R := fun i => by
    rw [← hS']; exact hcen _ (by rw [← hP.2.1]; exact hP.2.2.1.1 (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨i, rfl⟩)))
  have hR2 : ∀ f ∈ C₂'.R, f ∈ S' := fun f hf => hcen f (by rw [← hP.2.1]; exact hf)
  have hx2 : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1 := fun i =>
    MonomialUnits.exists_monomial_unit_div_of_isMonomial C₂' C' S' hS' hinv hR2 q4 (hP.2.2.2.1 i)
  have hxv : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1 := fun i =>
    MonomialUnits.exists_monomial_unit_div_of_isMonomial C₂' C' S' hS' hinv hR2 q4 (hP.2.2.2.2.1 i)
  exact ⟨c, ϑ, hϑ, C', q1, qa, qb, qc, q3, q4, hball c ϑ hϑ g2 C' hCR hx hC2 hv hx2 hxv⟩

end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
