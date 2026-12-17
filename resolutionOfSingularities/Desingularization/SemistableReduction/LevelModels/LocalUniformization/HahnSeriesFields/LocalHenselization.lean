import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall
namespace SecondChartPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem inv_mem_of_eq_localHenselization {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := by
  intro f hf h1
  have h : f ∈ (S : Set Ω) := hf
  rw [hS] at h
  have h2 := inv_mem_localHenselization_of_norm_eq_one h h1
  rw [← hS] at h2
  exact h2

theorem mem_of_mem_localHenselization {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) {f : Ω} (hf : f ∈ localHenselization (normValuation Ω) C'.R) : f ∈ S := by
  rw [← hS] at hf
  exact hf

theorem ring_le_of_eq_localHenselization {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) : C'.R ≤ S := fun f hf => mem_of_mem_localHenselization C' S hS (HenselizationSubalgebra.mem_localHenselization hf)

theorem secondScale_div_radiusVar_mem [CompleteSpace Ω] (Z : LaterGaussExtension Y) {L : IntermediateField k Ω}
    (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R)
    (hr : C'.r = Z.R₁.r) (hxn : ∀ i, ‖C'.x i‖ = ‖Z.R₁.x (Fin.cast hr i)‖)
    (hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R)
    (hx2 : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ,
      X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1)
    (hvm : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ,
      allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖allVars Z i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1)
    {γ₁ : k} {γ' : Fin Z.R₁.r → ℤ} (hγ₁ : γ₁ ≠ 0)
    (hmem : algebraMap k Ω γ₁ * ∏ i, C'.x i ^ γ' (Fin.cast hr i) ∈ C'.R)
    (hn : ‖((X.ν₂ : K) : Ω) / Y.u‖ = ‖algebraMap k Ω γ₁ * ∏ i, Z.R₁.x i ^ γ' i‖) :
    ((X.ν₂ : K) : Ω) / Y.u ∈ S := by
  have hinv := inv_mem_of_eq_localHenselization C' S hS
  have hx0 : ∀ l, C'.x l ≠ 0 := MonomialElements.boundaryCoord_ne_zero C'
  have hX2 : ∀ j, IsConstUnitMonomial S C'.x (X.C₂.x j) := fun j => by
    obtain ⟨γ, hγ, e, he, he1⟩ := hx2 j
    exact isConstUnitMonomial_of_div_mem hx0 hγ e (mem_of_mem_localHenselization C' S hS he) he1
  have hU : IsConstUnitMonomial S C'.x Y.u := by
    obtain ⟨γ, hγ, e, he, he1⟩ := hvm 0
    have hv : allVars Z 0 = Y.u := rfl
    rw [hv] at he he1
    exact isConstUnitMonomial_of_div_mem hx0 hγ e (mem_of_mem_localHenselization C' S hS he) he1
  have hN : IsConstUnitMonomial S C'.x ((X.ν₂ : K) : Ω) := by
    obtain ⟨γ, hγ, e, he, he1, α, hα⟩ := (X.h₂ true).mono
    rw [hα]
    have he1' : ‖e‖ = 1 := by
      have h : ‖e‖₊ = 1 := he1
      rw [← coe_nnnorm, h]
      rfl
    refine isConstUnitMonomial_mul hx0 (isConstUnitMonomial_mul hx0 (isConstUnitMonomial_algebraMap hγ) (isConstUnitMonomial_of_mem_of_norm_eq_one (mem_of_mem_localHenselization C' S hS (hC2 e he)) he1')) ?_
    exact isConstUnitMonomial_prod hx0 _ _ fun j _ => isConstUnitMonomial_zpow hx0 hinv (hX2 j) _
  obtain ⟨c, hc, E, hE, hE1, γ, hγ⟩ : IsConstUnitMonomial S C'.x (((X.ν₂ : K) : Ω) / Y.u) := by
    rw [div_eq_mul_inv]
    exact isConstUnitMonomial_mul hx0 hN (isConstUnitMonomial_inv hinv hU)
  set γ'' : Fin C'.r → ℤ := fun i => γ' (Fin.cast hr i) with hγ''
  have hnn : ∀ i, ‖C'.x i‖₊ ≠ 0 := fun i => nnnorm_ne_zero_iff.2 (hx0 i)
  have hc0 : algebraMap k Ω c ≠ 0 := (map_ne_zero _).2 hc
  have hg0 : algebraMap k Ω γ₁ ≠ 0 := (map_ne_zero _).2 hγ₁
  have e1 : ‖algebraMap k Ω c * ∏ i, C'.x i ^ γ i‖ = ‖algebraMap k Ω γ₁ * ∏ i, C'.x i ^ γ'' i‖ := by
    have h1 : ‖algebraMap k Ω c * ∏ i, C'.x i ^ γ i‖ = ‖((X.ν₂ : K) : Ω) / Y.u‖ := by
      rw [hγ, norm_mul, norm_mul, norm_mul, hE1, mul_one]
    rw [h1, hn, norm_mul, norm_mul, norm_prod, norm_prod]
    congr 1
    refine (Fintype.prod_equiv (finCongr hr) _ _ fun i => ?_).symm
    simp only [norm_zpow, γ'', finCongr_apply, hxn]
  have e2 : ‖algebraMap k Ω c‖₊ * ∏ i, ‖C'.x i‖₊ ^ γ i = ‖algebraMap k Ω γ₁‖₊ * ∏ i, ‖C'.x i‖₊ ^ γ'' i := by
    have h' : ‖algebraMap k Ω c * ∏ i, C'.x i ^ γ i‖₊ = ‖algebraMap k Ω γ₁ * ∏ i, C'.x i ^ γ'' i‖₊ := by
      ext
      exact e1
    rw [nnnorm_mul, nnnorm_mul, nnnorm_prod, nnnorm_prod] at h'
    simpa only [nnnorm_zpow] using h'
  have hP'' : ∏ i, ‖C'.x i‖₊ ^ γ'' i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hnn i)
  have hγeq : γ = γ'' := by
    have h0 := C'.valIndep.2 (γ - γ'') (γ₁ / c) (div_ne_zero hγ₁ hc) (by
      rw [Valuation.comap_apply, map_div₀, map_div₀]
      simp only [MonomialElements.normValuation_eq_nnnorm, Pi.sub_apply]
      rw [Finset.prod_congr rfl fun i _ => zpow_sub₀ (hnn i) (γ i) (γ'' i), Finset.prod_div_distrib,
        div_eq_div_iff hP'' (nnnorm_ne_zero_iff.2 hc0), mul_comm]
      exact e2)
    exact sub_eq_zero.1 h0
  have hcn : ‖algebraMap k Ω c‖₊ = ‖algebraMap k Ω γ₁‖₊ := by
    rw [hγeq] at e2
    exact mul_right_cancel₀ hP'' e2
  have hconst : algebraMap k Ω (c / γ₁) ∈ S := ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one S (by
    rw [MonomialElements.normValuation_eq_nnnorm, map_div₀, nnnorm_div, hcn, div_self (nnnorm_ne_zero_iff.2 hg0)])
  have e3 : algebraMap k Ω c * E * ∏ i, C'.x i ^ γ i =
      algebraMap k Ω (c / γ₁) * E * (algebraMap k Ω γ₁ * ∏ i, C'.x i ^ γ'' i) := by
    have e4 : algebraMap k Ω (c / γ₁) * E * (algebraMap k Ω γ₁ * ∏ i, C'.x i ^ γ'' i) =
        (algebraMap k Ω c / algebraMap k Ω γ₁ * algebraMap k Ω γ₁) * E * ∏ i, C'.x i ^ γ'' i := by
      rw [map_div₀]
      ring
    rw [e4, div_mul_cancel₀ _ hg0, hγeq]
  rw [hγ, e3]
  exact mul_mem (mul_mem hconst hE) (ring_le_of_eq_localHenselization C' S hS hmem)

end SecondChartPoints
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
