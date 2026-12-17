import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.PointNormBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsExtensionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartAdjoinVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall
namespace SecondChartPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem inv_mem_localHenselization_of_norm_eq_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {f : Ω} (hf : f ∈ localHenselization (normValuation Ω) B) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ localHenselization (normValuation Ω) B := by
  obtain ⟨G, θ₀, θ, h1', h2, h3, h4, h5, h6, p, hp, q, hq, hq1, hpq⟩ := hf
  refine ⟨G, θ₀, θ, h1', h2, h3, h4, h5, h6, q, hq, p, hp, ?_, by rw [hpq, inv_div]⟩
  have e : normValuation Ω f = 1 := by rw [MonomialElements.normValuation_eq_nnnorm]; ext; simp [h1]
  rw [hpq, map_div₀, hq1, div_one] at e
  exact e

def IsConstUnitMonomial (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {r : ℕ} (x : Fin r → Ω) (z : Ω) : Prop :=
  ∃ c : k, c ≠ 0 ∧ ∃ E ∈ S, ‖E‖ = 1 ∧ ∃ γ : Fin r → ℤ, z = algebraMap k Ω c * E * ∏ i, x i ^ γ i

section
variable {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω}

theorem isConstUnitMonomial_of_mem_of_norm_eq_one {E : Ω} (hE : E ∈ S) (h1 : ‖E‖ = 1) : IsConstUnitMonomial S x E :=
  ⟨1, one_ne_zero, E, hE, h1, 0, by simp⟩

theorem isConstUnitMonomial_algebraMap {c : k} (hc : c ≠ 0) : IsConstUnitMonomial S x (algebraMap k Ω c) :=
  ⟨c, hc, 1, one_mem S, norm_one, 0, by simp⟩

theorem isConstUnitMonomial_mul (hx : ∀ i, x i ≠ 0) {f g : Ω} (hf : IsConstUnitMonomial S x f) (hg : IsConstUnitMonomial S x g) : IsConstUnitMonomial S x (f * g) := by
  obtain ⟨c, hc, e, he, he1, a, rfl⟩ := hf
  obtain ⟨c', hc', e', he', he1', b, rfl⟩ := hg
  refine ⟨c * c', mul_ne_zero hc hc', e * e', mul_mem he he', by rw [norm_mul, he1, he1', one_mul], a + b, ?_⟩
  have : ∀ i, x i ^ (a + b) i = x i ^ a i * x i ^ b i := fun i => zpow_add₀ (hx i) _ _
  simp only [this, Finset.prod_mul_distrib, map_mul]
  ring

theorem isConstUnitMonomial_inv (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : Ω} (hf : IsConstUnitMonomial S x f) : IsConstUnitMonomial S x f⁻¹ := by
  obtain ⟨c, hc, e, he, he1, a, rfl⟩ := hf
  refine ⟨c⁻¹, inv_ne_zero hc, e⁻¹, hinv e he he1, by rw [norm_inv, he1, inv_one], -a, ?_⟩
  simp only [mul_inv, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀]

theorem isConstUnitMonomial_zpow (hx : ∀ i, x i ≠ 0) (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : Ω} (hf : IsConstUnitMonomial S x f) (n : ℤ) :
    IsConstUnitMonomial S x (f ^ n) := by
  have hn : ∀ m : ℕ, IsConstUnitMonomial S x (f ^ m) := by
    intro m
    induction m with
    | zero => simpa using isConstUnitMonomial_of_mem_of_norm_eq_one (x := x) (one_mem S) norm_one
    | succ m ih => rw [pow_succ]; exact isConstUnitMonomial_mul hx ih hf
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hn m
  · rw [zpow_neg, zpow_natCast]
    exact isConstUnitMonomial_inv hinv (hn m)

theorem isConstUnitMonomial_prod (hx : ∀ i, x i ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, IsConstUnitMonomial S x (f i)) :
    IsConstUnitMonomial S x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isConstUnitMonomial_of_mem_of_norm_eq_one (x := x) (one_mem S) norm_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isConstUnitMonomial_mul hx (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isConstUnitMonomial_of_div_mem (hx : ∀ i, x i ≠ 0) {z : Ω} {c : k} (hc : c ≠ 0) (e : Fin r → ℤ)
    (hz : z / (algebraMap k Ω c * ∏ l, x l ^ e l) ∈ S)
    (h1 : ‖z / (algebraMap k Ω c * ∏ l, x l ^ e l)‖ = 1) : IsConstUnitMonomial S x z := by
  refine ⟨c, hc, _, hz, h1, e, ?_⟩
  have hM : ∏ l, x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hx l)
  have hc' : algebraMap k Ω c ≠ 0 := (map_ne_zero _).2 hc
  have h := div_mul_cancel₀ z (mul_ne_zero hc' hM)
  rw [mul_comm (algebraMap k Ω c) (z / _), mul_assoc]
  exact h.symm
end

end SecondChartPoints
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
