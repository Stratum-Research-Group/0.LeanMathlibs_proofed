import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAlgebraicIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem norm_le_one_of_mem_centerSubalgebra_sup_adjoin {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (ha1 : ∀ i, ‖a i‖ = 1) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) {f : Ω}
    (hf : f ∈ localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) : ‖f‖ ≤ 1 := by
  obtain ⟨pg, ph, hh, rfl⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra hf
  rw [norm_div, hh, div_one]
  exact norm_evalAlgHom_le_one ha1 hB1 pg

theorem norm_le_one_of_mem_valuationChart_ring {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) : ∀ f ∈ C.R, ‖f‖ ≤ 1 := fun f hf => by
  have h := UnitBallMonomials.valuation_le_one C ⟨f, hf⟩
  exact normValuation_le_one_iff.1 h

theorem norm_apply_eq_one_of_norm_eq_one {T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (ψ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (h1 : ∀ f : T, ‖ψ f - f‖ < 1) (e : T) (he : ‖(e : Ω)‖ = 1) :
    ‖ψ e‖ = 1 := by
  rw [← he]
  exact norm_eq_of_norm_sub_lt (by rw [he]; exact h1 e)

theorem exists_groundValuationRing_mul_eq (γ : k) (hγ : γ ≠ 0) : ∃ g₁ g₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₁ ≠ 0 ∧
    algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ ≠ 0 ∧ algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₁ * algebraMap k Ω γ = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ := by
  have hA : algebraMap k Ω γ ≠ 0 := (map_ne_zero _).2 hγ
  rcases le_total (normValuation Ω (algebraMap k Ω γ)) 1 with h | h
  · refine ⟨1, ⟨γ, (Valuation.mem_integer_iff _ _).2 (by rw [Valuation.comap_apply]; exact h)⟩, by simp, hA, ?_⟩
    rw [map_one, one_mul]; rfl
  · have hi : normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ h
    refine ⟨⟨γ⁻¹, (Valuation.mem_integer_iff _ _).2 (by rw [Valuation.comap_apply]; exact hi)⟩, 1, ?_, by simp, ?_⟩
    · show algebraMap k Ω γ⁻¹ ≠ 0
      rw [map_inv₀]; exact inv_ne_zero hA
    · show algebraMap k Ω γ⁻¹ * algebraMap k Ω γ = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω 1
      rw [map_inv₀, inv_mul_cancel₀ hA, map_one]

theorem norm_apply_eq_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRLeT : C.R ≤ T)
    (ψ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (h1 : ∀ f : T, ‖ψ f - f‖ < 1)
    (hx : ∀ j, ‖ψ ⟨C.x j, hRLeT (C.x_mem j).1⟩ - C.x j‖ < ‖C.x j‖)
    {μ : Ω} (hμ : C.IsMonomial μ) (hμT : μ ∈ C.R) : ‖ψ ⟨μ, hRLeT hμT⟩‖ = ‖μ‖ := by
  classical
  obtain ⟨γ, hγ, e, heR, he1, c, rfl⟩ := hμ
  obtain ⟨g₁, g₂, hg₁, -, hgg⟩ := exists_groundValuationRing_mul_eq (Ω := Ω) γ hγ
  have he : ‖e‖ = 1 := congrArg NNReal.toReal he1
  let xT : Fin C.r → T := fun j => ⟨C.x j, hRLeT (C.x_mem j).1⟩
  have hxn : ∀ j, ‖ψ (xT j)‖ = ‖C.x j‖ := fun j => norm_eq_of_norm_sub_lt (hx j)
  have hx0 : ∀ j, C.x j ≠ 0 := fun j => C.valIndep.1 j
  let cp : Fin C.r → ℕ := fun j => (c j).toNat
  let cm : Fin C.r → ℕ := fun j => (-c j).toNat
  have hc : ∀ j, C.x j ^ c j = C.x j ^ cp j / C.x j ^ cm j := fun j => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx0 j)]
    congr 1; simp only [cp, cm]; omega
  have hprod : ∏ j, C.x j ^ c j = (∏ j, C.x j ^ cp j) / ∏ j, C.x j ^ cm j := by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun j _ => hc j
  have hBm0 : ∏ j, C.x j ^ cm j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j)
  let A : T := ∏ j, xT j ^ cp j
  let Bm : T := ∏ j, xT j ^ cm j
  have hA : (A : Ω) = ∏ j, C.x j ^ cp j := by simp [A, xT]
  have hBm : (Bm : Ω) = ∏ j, C.x j ^ cm j := by simp [Bm, xT]
  let eT : T := ⟨e, hRLeT heR⟩
  have key : algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) T g₁ * (⟨algebraMap k Ω γ * e * ∏ j, C.x j ^ c j, hRLeT hμT⟩ : T) * Bm =
      algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) T g₂ * eT * A := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hA, hBm, eT]
    rw [hprod, ← hgg]
    field_simp
  have hk := congrArg (fun t => ‖ψ t‖) key
  simp only [map_mul, norm_mul, AlgHom.commutes, A, Bm, map_prod, map_pow, norm_prod, norm_pow, hxn] at hk
  rw [norm_apply_eq_one_of_norm_eq_one ψ h1 eT he] at hk
  have hBn0 : ∏ j, ‖C.x j‖ ^ cm j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx0 j))
  have hR : ‖algebraMap k Ω γ * e * ∏ j, C.x j ^ c j‖ =
      ‖algebraMap k Ω γ‖ * (∏ j, ‖C.x j‖ ^ cp j) / ∏ j, ‖C.x j‖ ^ cm j := by
    rw [norm_mul, norm_mul, he, mul_one, hprod, norm_div, norm_prod, norm_prod, mul_div_assoc]
    simp only [norm_pow]
  have hn : ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₁‖ * ‖algebraMap k Ω γ‖ =
      ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂‖ := by
    rw [← norm_mul, hgg]
  rw [hR, eq_div_iff hBn0]
  apply mul_left_cancel₀ (norm_ne_zero_iff.2 hg₁)
  linear_combination hk - (∏ j, ‖C.x j‖ ^ cp j) * hn

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
