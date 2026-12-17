import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DerivationExtensionToLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialsOverResidueConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u v
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem eq_zero_of_isDerivationAlong_of_vanish_on_logCoordinates {ξ : Subalgebra vk.integer K} {π : IdealSheaf vk K} (c : LogCoordinates ξ (π ξ)) {L : Type v} [Field L] [Algebra vk.integer L]
    (Ψ : ξ →ₐ[vk.integer] L) (hΨ0 : ∀ x : ξ, (x : K) ∈ nonunitsIn ξ → Ψ x = 0) (hΨu : ∀ x : ξ, IsUnitIn ξ (x : K) → Ψ x ≠ 0)
    (Λ : ξ → L) (hΛ : IsDerivationAlong Ψ Λ)
    (hW : ∀ i (h : c.W i ∈ ξ), Λ ⟨c.W i, h⟩ = 0) (hy : ∀ l (h : c.y l ∈ ξ), Λ ⟨c.y l, h⟩ = 0)
    (he : ∀ q ∈ polytopeMonoid vk c.t, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c.t → ∀ h : monomialTerm c.e q ∈ ξ, Λ ⟨monomialTerm c.e q, h⟩ = 0) :
    ∀ x : ξ, Λ x = 0 := by
  classical
  have hWξ : ∀ i, c.W i ∈ ξ := fun i => by
    have := (c.res.1 (MvPolynomial.X i) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isPrimitive_X i)).1
    rwa [MvPolynomial.aeval_X] at this
  have hNξ : ∀ g, g ∈ nonunitsIn ξ → g ∈ ξ := fun g hg => hg.1
  have hspan : ∀ g (hg : g ∈ nonunitsIn ξ), Λ ⟨g, hNξ g hg⟩ = 0 := by
    intro g hg
    have hg' := hg
    rw [c.maxl] at hg'
    change g ∈ Submodule.span ξ _ at hg'
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, ha0, hai, rfl⟩ | ⟨l, rfl⟩
      · exact he a ha ha0 hai _
      · exact hy l _
    | zero =>
      have : (⟨0, hNξ 0 hg⟩ : ξ) = 0 := rfl
      rw [this]; exact hΛ.map_zero
    | add x y hx hy' ihx ihy =>
      have hx' : x ∈ nonunitsIn ξ := by rw [c.maxl]; exact hx
      have hy'' : y ∈ nonunitsIn ξ := by rw [c.maxl]; exact hy'
      have : (⟨x + y, hNξ _ hg⟩ : ξ) = ⟨x, hNξ x hx'⟩ + ⟨y, hNξ y hy''⟩ := rfl
      rw [this, hΛ.add, ihx hx', ihy hy'', add_zero]
    | smul r x hx ihx =>
      have hx' : x ∈ nonunitsIn ξ := by rw [c.maxl]; exact hx
      have : (⟨r • x, hNξ _ hg⟩ : ξ) = r * ⟨x, hNξ x hx'⟩ := rfl
      rw [this, hΛ.leib, ihx hx', hΨ0 ⟨x, hNξ x hx'⟩ hx', mul_zero, zero_mul, add_zero]
  intro x
  obtain ⟨q, hqo, hq0, hq1⟩ := c.sep x x.2
  obtain ⟨q, rfl⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_map_eq_of_valuation_coeff_le_one q hqo
  rw [MvPolynomial.aeval_map_algebraMap] at hq0
  rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] at hq1
  let v : Option (Fin c.d) → ξ := fun o => Option.elim o x (fun i => ⟨c.W i, hWξ i⟩)
  have hv : (fun o => ((v o : ξ) : K)) = fun o => Option.elim o (x : K) c.W := by
    funext o; cases o <;> rfl
  have e1 := aeval_coe_eq_coe_aeval ξ v q
  have e2 := aeval_coe_eq_coe_aeval ξ v (MvPolynomial.pderiv none q)
  rw [hv] at e1 e2
  rw [e1] at hq0
  rw [e2] at hq1
  have h1 := hspan _ hq0
  have h2 : (⟨_, hNξ _ hq0⟩ : ξ) = MvPolynomial.aeval v q := rfl
  rw [h2, hΛ.map_aeval, Fintype.sum_option] at h1
  have h3 : ∑ i : Fin c.d, Ψ (MvPolynomial.aeval v (MvPolynomial.pderiv (some i) q)) * Λ (v (some i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have : Λ (v (some i)) = 0 := hW i (hWξ i)
      rw [this, mul_zero]
  rw [h3, add_zero] at h1
  have hu := hΨu _ hq1
  exact (mul_eq_zero.mp h1).resolve_left hu

theorem exists_ne_zero_relation_coeff_zero_of_powerSeries_relation {σ : Type} [DecidableEq σ] {κ : Type u} [Field κ] {N : ℕ} {ι : Type*}
    (μ : Fin N → MvPowerSeries σ κ) (hμ : μ ≠ 0) (F : Fin N → ι → MvPowerSeries σ κ)
    (hF : ∀ f, ∑ j, μ j * F j f = 0) :
    ∃ a : Fin N → κ, a ≠ 0 ∧ ∀ f, ∑ j, a j * coeff 0 (F j f) = 0 := by
  classical
  have hex : ∃ n, ∃ α : σ →₀ ℕ, α.degree = n ∧ ∃ j, coeff α (μ j) ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, μ j ≠ 0 := by
      by_contra h; push Not at h; exact hμ (funext h)
    obtain ⟨α, hα⟩ : ∃ α, coeff α (μ j) ≠ 0 := by
      by_contra h; push Not at h; exact hj (MvPowerSeries.ext fun α => by simpa using h α)
    exact ⟨_, α, rfl, j, hα⟩
  obtain ⟨α, hαd, j0, hj0⟩ := Nat.find_spec hex
  have hmin : ∀ β : σ →₀ ℕ, β.degree < Nat.find hex → ∀ j, coeff β (μ j) = 0 := by
    intro β hβ j
    by_contra h
    exact Nat.find_min hex hβ ⟨β, rfl, j, h⟩
  refine ⟨fun j => coeff α (μ j), fun h => hj0 (congrFun h j0), fun f => ?_⟩
  have h0 := congrArg (coeff α) (hF f)
  rw [map_sum, map_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul, Finset.sum_eq_single (α, 0)]
  · intro p hp hne
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h2 : p.2 ≠ 0 := by
      intro h2; apply hne
      exact Prod.ext (by rw [← hp', h2, add_zero]) h2
    have hd : p.1.degree < Nat.find hex := by
      have h3 : p.1.degree + p.2.degree = α.degree := by rw [← map_add, hp']
      have : p.2.degree ≠ 0 := fun h => h2 ((Finsupp.degree_eq_zero_iff _).mp h)
      omega
    rw [hmin _ hd j, zero_mul]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
