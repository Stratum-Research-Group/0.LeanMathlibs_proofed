import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormPreservingSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialPropertiesOfAdmissibleBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartDecomposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics.Specialization.MonomialUnits
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {L L' : IntermediateField k Ω}

theorem zpow_mem_of_norm_eq_one (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) {v : Ω} (hv : v ∈ S)
    (h1 : ‖v‖ = 1) (n : ℤ) : v ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact pow_mem hv m
  · rw [zpow_neg, zpow_natCast]
    refine hinv _ (pow_mem hv m) ?_
    show ‖v ^ m‖₊ = 1
    ext; simp [h1]

theorem exists_monomial_unit_div_of_isMonomial (C₂' : ValuationChart (normValuation Ω) L) (C' : ValuationChart (normValuation Ω) L') (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (hR : ∀ f ∈ C₂'.R, f ∈ S)
    (q4 : ∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) {ψ : Ω} (hψ : C₂'.IsMonomial ψ) :
    ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, ψ / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖ψ / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1 := by
  classical
  choose G hG E hE hE1 using q4
  obtain ⟨γ, hγ, u, hu, hu1, a, rfl⟩ := hψ
  have hm : (∏ l, C'.x l ^ (∑ j, a j • E j) l) = ∏ j, (∏ l, C'.x l ^ E j l) ^ a j := by
    change laurentMonomial C'.x (∑ j, a j • E j) = ∏ j, laurentMonomial C'.x (E j) ^ a j
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductChartsFromDecompositions.laurentMonomial_sum C'.boundaryCoord_ne_zero]
    exact Finset.prod_congr rfl fun j _ => laurentMonomial_zsmul _ _
  set γ' : k := γ * ∏ j, G j ^ a j with hγ'
  have hγ'0 : γ' ≠ 0 := mul_ne_zero hγ (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hG j))
  have hA : algebraMap k Ω γ ≠ 0 := (map_ne_zero _).2 hγ
  have hq : algebraMap k Ω γ * u * (∏ j, C₂'.x j ^ a j) / (algebraMap k Ω γ' * ∏ l, C'.x l ^ (∑ j, a j • E j) l) =
      u * ∏ j, (C₂'.x j / (algebraMap k Ω (G j) * ∏ l, C'.x l ^ E j l)) ^ a j := by
    rw [hm, hγ']
    simp only [map_mul, map_prod, map_zpow₀, div_zpow, mul_zpow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [mul_assoc (algebraMap k Ω γ) u, mul_assoc (algebraMap k Ω γ) (∏ x, (algebraMap k Ω) (G x) ^ a x), mul_div_mul_left _ _ hA,
      mul_div_assoc]
  have hvS : ∀ j, C₂'.x j / (algebraMap k Ω (G j) * ∏ l, C'.x l ^ E j l) ∈ S := fun j => by
    rw [← SetLike.mem_coe, hS]; exact hE j
  have hu' : ‖u‖ = 1 := by
    have h : ‖u‖₊ = 1 := hu1
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  refine ⟨γ', hγ'0, ∑ j, a j • E j, ?_, ?_⟩
  · rw [hq, ← hS, SetLike.mem_coe]
    exact mul_mem (hR u hu) (prod_mem fun j _ => zpow_mem_of_norm_eq_one S hinv (hvS j) (hE1 j) (a j))
  · rw [hq, norm_mul, norm_prod, hu', one_mul]
    exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hE1 j, one_zpow]

end BallDynamics.Specialization.MonomialUnits
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
