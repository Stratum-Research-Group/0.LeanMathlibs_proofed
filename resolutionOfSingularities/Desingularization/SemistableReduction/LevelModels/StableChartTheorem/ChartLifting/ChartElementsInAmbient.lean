import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.SubalgebraToAmbient
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.PositiveCharUniformization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}
  {r c s : ℕ} {π : groundValuationRing k w} {R : Subalgebra (groundValuationRing k w) K} {x : Fin (r + 1) → K} {y : Fin c → K} {W : Fin s → K}

theorem exists_isAffineModel_eq_localizationAtCenter (hA : ChartRingIsLocalizationOfFG k Ω w) (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) :
    ∃ B : Subalgebra (groundValuationRing k w) Ω, IsAffineModel w K B ∧ ((subalgebraToAmbient R : Subalgebra (groundValuationRing k w) Ω) : Set Ω) = localizationAtCenter w B := by
  obtain ⟨B, hfg, hle, hfr, hR⟩ := hA K r c s π R x y W h
  refine ⟨subalgebraToAmbient B, ⟨by rw [subalgebraToAmbient_eq_map]; exact hfg.map _, ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact hle g hg
  · obtain ⟨g, hg, h', hh, e⟩ := hfr ⟨f, hf⟩
    refine ⟨g, mem_subalgebraToAmbient.2 hg, h', mem_subalgebraToAmbient.2 hh, ?_⟩
    have := congrArg Subtype.val e
    simpa using this
  · rintro ⟨_, ⟨g, -, rfl⟩, _, ⟨h', -, rfl⟩, rfl⟩
    exact div_mem g.2 h'.2
  · ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨a, ha, b, hb, hb1, e⟩ := (hR g).1 hg
      exact ⟨a, mem_subalgebraToAmbient.2 ha, b, mem_subalgebraToAmbient.2 hb, hb1, by rw [e]; rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hb1, rfl⟩
      exact ⟨a / b, (hR _).2 ⟨a, ha, b, hb, hb1, rfl⟩, rfl⟩

theorem exists_combination_coe_of_lt_one (hM : ChartCenterGeneratedByCoordinates k Ω w) (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) :
    ∀ f ∈ subalgebraToAmbient R, w f < 1 → ∃ (ϖ : k) (a₀ a' : Ω) (a : Fin r → Ω) (b : Fin c → Ω),
      w (algebraMap k Ω ϖ) < 1 ∧ a₀ ∈ subalgebraToAmbient R ∧ a' ∈ subalgebraToAmbient R ∧ (∀ i, a i ∈ subalgebraToAmbient R) ∧ (∀ j, b j ∈ subalgebraToAmbient R) ∧
      f = algebraMap k Ω ϖ * a₀ + a' * (x 0 : Ω) + ∑ i, a i * (x i.succ : Ω) + ∑ j, b j * (y j : Ω) := by
  intro f hf hlt
  obtain ⟨g, hg, hgf⟩ := hf
  subst hgf
  obtain ⟨ϖ, a₀, a', a, b, h1, h2, h3, h4, h5, he⟩ := hM K r c s π R x y W h g hg hlt
  refine ⟨ϖ, a₀, a', fun i => a i, fun j => b j, h1, mem_subalgebraToAmbient.2 h2, mem_subalgebraToAmbient.2 h3, fun i => mem_subalgebraToAmbient.2 (h4 i),
    fun j => mem_subalgebraToAmbient.2 (h5 j), ?_⟩
  rw [he]; push_cast; rfl

theorem exists_separable_polynomial_coe_of_isEtaleSemistableChart (hS : ChartResidueSeparable k Ω w) (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) :
    ∀ f ∈ subalgebraToAmbient R, ∃ G : (MvPolynomial (Fin s) (groundValuationRing k w))[X],
      w ((G.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom).eval f) < 1 ∧
      w ((derivative (G.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom)).eval f) = 1 := by
  intro f hf
  obtain ⟨g, hg, hgf⟩ := hf
  subst hgf
  obtain ⟨G, h1, h2⟩ := hS K r c s π R x y W h g hg
  refine ⟨G, ?_, ?_⟩
  · rw [polynomial_map_aeval_coe, ← coe_polynomial_eval]; exact h1
  · rw [polynomial_map_aeval_coe, Polynomial.derivative_map, ← coe_polynomial_eval]; exact h2

theorem valuation_coe_eq_one_of_mem_of_inv_mem (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) {u : K} (hu0 : u ≠ 0)
    (hu : u ∈ R) (hui : u⁻¹ ∈ R) : w (u : Ω) = 1 := by
  have h1 := restrictValuation_le_one_of_mem h u hu
  have h2 := restrictValuation_le_one_of_mem h _ hui
  have e : restrictValuation w K u * restrictValuation w K u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  have h3 : (1 : ℝ≥0) ≤ restrictValuation w K u := by
    calc (1 : ℝ≥0) = restrictValuation w K u * restrictValuation w K u⁻¹ := e.symm
      _ ≤ restrictValuation w K u := mul_le_of_le_one_right (by positivity) h2
  exact le_antisymm h1 h3

theorem exists_coe_eq_unit_mul_prod_of_isMonomial (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) (ψ : K) (hψ : Desingularization.SemistableReduction.PositiveCharUniformization.IsMonomial R x ψ) :
    ∃ γ : k, γ ≠ 0 ∧ ∃ e ∈ subalgebraToAmbient R, w e = 1 ∧ ∃ a : Fin r → ℤ,
      (ψ : Ω) = algebraMap k Ω γ * e * ∏ i, (x i.succ : Ω) ^ a i := by
  obtain ⟨γ, a, u, hγ, hu0, huR, huiR, e⟩ := hψ
  refine ⟨γ, hγ, (u : Ω), mem_subalgebraToAmbient.2 huR, valuation_coe_eq_one_of_mem_of_inv_mem h hu0 huR huiR, a, ?_⟩
  have hz : ∀ i, ((x i.succ ^ a i : K) : Ω) = (x i.succ : Ω) ^ a i := fun i => map_zpow₀ K.val _ _
  rw [e]; push_cast; simp only [hz]; ring

theorem exists_coe_eq_algebraMap_mul_of_isPseudouniformizerMultiple (ψ : K) (hψ : IsPseudouniformizerMultiple R ψ) :
    ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ subalgebraToAmbient R, (ψ : Ω) = algebraMap k Ω ϖ * g := by
  obtain ⟨ϖ, hϖ, g, hg, e⟩ := hψ
  refine ⟨ϖ, hϖ, (g : Ω), mem_subalgebraToAmbient.2 hg, ?_⟩
  rw [e]; push_cast; rfl

end Desingularization.SemistableReduction.LevelSubrings
