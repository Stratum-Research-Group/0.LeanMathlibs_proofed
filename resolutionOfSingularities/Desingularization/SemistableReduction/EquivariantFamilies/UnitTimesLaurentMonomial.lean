import Desingularization.SemistableReduction.EquivariantFamilies.AdmissibleComposition
import Desingularization.SemistableReduction.StableCharts.UnitBallProductChart
import Desingularization.SemistableReduction.StableCharts.BallPointExtensionHypotheses
import Desingularization.SemistableReduction.StableCharts.ProductChartExistence
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints
namespace LocalHenselizationBoundary
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem inv_mem_localHenselization_of_norm_eq_one {B : Subalgebra k Ω} {f : Ω} (hf : f ∈ localHenselization (normValuation Ω) B) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ localHenselization (normValuation Ω) B := by
  obtain ⟨G, θ₀, θ, h1', h2, h3, h4, h5, h6, p, hp, q, hq, hq1, hpq⟩ := hf
  refine ⟨G, θ₀, θ, h1', h2, h3, h4, h5, h6, q, hq, p, hp, ?_, by rw [hpq, inv_div]⟩
  have e : normValuation Ω f = 1 := by rw [MonomialElements.normValuation_eq_nnnorm]; ext; simp [h1]
  rw [hpq, map_div₀, hq1, div_one] at e; exact e

def IsUnitTimesLaurentMonomial (S : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (z : Ω) : Prop :=
  ∃ E ∈ S, ‖E‖ = 1 ∧ ∃ γ : Fin r → ℤ, z = E * ∏ i, x i ^ γ i

section
variable {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω}

theorem isUnitTimesLaurentMonomial_of_norm_eq_one {E : Ω} (hE : E ∈ S) (h1 : ‖E‖ = 1) : IsUnitTimesLaurentMonomial S x E := ⟨E, hE, h1, 0, by simp⟩

theorem isUnitTimesLaurentMonomial_mul (hx : ∀ i, x i ≠ 0) {f g : Ω} (hf : IsUnitTimesLaurentMonomial S x f) (hg : IsUnitTimesLaurentMonomial S x g) : IsUnitTimesLaurentMonomial S x (f * g) := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  obtain ⟨e', he', he1', b, rfl⟩ := hg
  refine ⟨e * e', mul_mem he he', by rw [norm_mul, he1, he1', one_mul], a + b, ?_⟩
  have : ∀ i, x i ^ (a + b) i = x i ^ a i * x i ^ b i := fun i => zpow_add₀ (hx i) _ _
  simp only [this, Finset.prod_mul_distrib]; ring

theorem isUnitTimesLaurentMonomial_inv (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : Ω} (hf : IsUnitTimesLaurentMonomial S x f) : IsUnitTimesLaurentMonomial S x f⁻¹ := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  refine ⟨e⁻¹, hinv e he he1, by rw [norm_inv, he1, inv_one], -a, ?_⟩
  simp only [mul_inv, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem isUnitTimesLaurentMonomial_zpow (hx : ∀ i, x i ≠ 0) (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : Ω} (hf : IsUnitTimesLaurentMonomial S x f) (n : ℤ) :
    IsUnitTimesLaurentMonomial S x (f ^ n) := by
  have hn : ∀ m : ℕ, IsUnitTimesLaurentMonomial S x (f ^ m) := by
    intro m; induction m with
    | zero => simpa using isUnitTimesLaurentMonomial_of_norm_eq_one (x := x) (one_mem S) norm_one
    | succ m ih => rw [pow_succ]; exact isUnitTimesLaurentMonomial_mul hx ih hf
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hn m
  · rw [zpow_neg, zpow_natCast]; exact isUnitTimesLaurentMonomial_inv hinv (hn m)

theorem isUnitTimesLaurentMonomial_prod (hx : ∀ i, x i ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, IsUnitTimesLaurentMonomial S x (f i)) :
    IsUnitTimesLaurentMonomial S x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitTimesLaurentMonomial_of_norm_eq_one (x := x) (one_mem S) norm_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitTimesLaurentMonomial_mul hx (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isUnitTimesLaurentMonomial_of_div_prod_zpow (hx : ∀ i, x i ≠ 0) {z : Ω} (e : Fin r → ℤ) (hz : z / ∏ l, x l ^ e l ∈ S)
    (h1 : ‖z / ∏ l, x l ^ e l‖ = 1) : IsUnitTimesLaurentMonomial S x z := by
  refine ⟨_, hz, h1, e, ?_⟩
  have hM : ∏ l, x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hx l)
  rw [div_mul_cancel₀ _ hM]
end

end LocalHenselizationBoundary
end Desingularization.SemistableReduction.EquivariantActions
