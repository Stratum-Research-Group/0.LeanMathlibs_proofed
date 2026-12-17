import Desingularization.SemistableReduction.StableCharts.NormPreservingSpecialization
import Desingularization.SemistableReduction.ChartsOfValuations.ChartMonomialProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions.Specialization.MonomialDivision
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {L L' : IntermediateField k Ω}

theorem zpow_mem_of_norm_eq_one (S : Subalgebra k Ω) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) {v : Ω} (hv : v ∈ S)
    (h1 : ‖v‖ = 1) (n : ℤ) : v ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem hv m
  · rw [zpow_neg, zpow_natCast]
    refine hinv _ (pow_mem hv m) ?_
    show ‖v ^ m‖₊ = 1
    ext
    simp [h1]

theorem exists_div_monomial_mem_localHenselization_of_isMonomial (C₂' : MonomialChart (normValuation Ω) L) (C' : MonomialChart (normValuation Ω) L') (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (hR : ∀ f ∈ C₂'.R, f ∈ S)
    (q4 : ∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1) {ψ : Ω} (hψ : C₂'.IsMonomial ψ) :
    ∃ e : Fin C'.r → ℤ, ψ / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧ ‖ψ / ∏ l, C'.x l ^ e l‖ = 1 := by
  classical
  choose E hE hE1 using q4
  obtain ⟨u, hu, hu1, a, rfl⟩ := hψ
  have hm : (∏ l, C'.x l ^ (∑ j, a j • E j) l) = ∏ j, (∏ l, C'.x l ^ E j l) ^ a j := by
    change laurentMonomial C'.x (∑ j, a j • E j) = ∏ j, laurentMonomial C'.x (E j) ^ a j
    rw [Desingularization.SemistableReduction.Charts.MonomialDivisibility.laurentMonomial_sum C'.monomialCoordinates_ne_zero]
    exact Finset.prod_congr rfl fun j _ => laurentMonomial_zsmul _ _
  have hq : u * (∏ j, C₂'.x j ^ a j) / ∏ l, C'.x l ^ (∑ j, a j • E j) l =
      u * ∏ j, (C₂'.x j / ∏ l, C'.x l ^ E j l) ^ a j := by
    rw [hm, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [div_zpow]
  have hvS : ∀ j, C₂'.x j / ∏ l, C'.x l ^ E j l ∈ S := fun j => by
    rw [← SetLike.mem_coe, hS]
    exact hE j
  have hu' : ‖u‖ = 1 := by
    have h : ‖u‖₊ = 1 := hu1
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  refine ⟨∑ j, a j • E j, ?_, ?_⟩
  · rw [hq, ← hS, SetLike.mem_coe]
    exact mul_mem (hR u hu) (prod_mem fun j _ => zpow_mem_of_norm_eq_one S hinv (hvS j) (hE1 j) (a j))
  · rw [hq, norm_mul, norm_prod, hu', one_mul]
    exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hE1 j, one_zpow]

end TowerExtensions.Specialization.MonomialDivision
end Desingularization.SemistableReduction.FormalFlows
