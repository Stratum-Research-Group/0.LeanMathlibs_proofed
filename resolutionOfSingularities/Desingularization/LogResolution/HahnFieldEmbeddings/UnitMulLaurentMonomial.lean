import Desingularization.LogResolution.HahnFieldEmbeddings.AlgHomNormBounds
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinNorms
import Desingularization.LogResolution.StableChartRefinement.BallPoints
import Desingularization.LogResolution.StableChartRefinement.ProductChartExistence
import Desingularization.LogResolution.ValuationCharts.ChartProperties
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem inv_mem_localHenselization_of_norm_eq_one [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω}
    (hf : f ∈ localHenselization κg (normValuation Ω) C.R) (h1 : ‖f‖ = 1) : f⁻¹ ∈ localHenselization κg (normValuation Ω) C.R := by
  have e : localHenselization κg (normValuation Ω) C.R = Desingularization.LogResolution.ThickLocalUniformization.henselValues κg C.R.toSubring := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization_centerRing_eq_henselValues κg C
  rw [e] at hf ⊢
  exact (Desingularization.LogResolution.ThickLocalUniformization.henselValues.isValuationLocal_subring (Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isValuationLocal_centerRing C) hf.1).inv f hf h1

def IsUnitMulLaurentMonomial (S : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (z : Ω) : Prop :=
  ∃ E ∈ S, ‖E‖ = 1 ∧ ∃ γ : Fin r → ℤ, z = E * ∏ i, x i ^ γ i

section
variable {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω}

theorem isUnitMulLaurentMonomial_of_norm_eq_one {E : Ω} (hE : E ∈ S) (h1 : ‖E‖ = 1) : IsUnitMulLaurentMonomial S x E := ⟨E, hE, h1, 0, by simp⟩

theorem isUnitMulLaurentMonomial_mul (hx : ∀ i, x i ≠ 0) {f g : Ω} (hf : IsUnitMulLaurentMonomial S x f) (hg : IsUnitMulLaurentMonomial S x g) : IsUnitMulLaurentMonomial S x (f * g) := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  obtain ⟨e', he', he1', b, rfl⟩ := hg
  refine ⟨e * e', mul_mem he he', by rw [norm_mul, he1, he1', one_mul], a + b, ?_⟩
  have h : ∀ i, x i ^ (a + b) i = x i ^ a i * x i ^ b i := fun i => zpow_add₀ (hx i) _ _
  simp only [h, Finset.prod_mul_distrib]
  ring

theorem isUnitMulLaurentMonomial_inv (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : Ω} (hf : IsUnitMulLaurentMonomial S x f) : IsUnitMulLaurentMonomial S x f⁻¹ := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  refine ⟨e⁻¹, hinv e he he1, by rw [norm_inv, he1, inv_one], -a, ?_⟩
  simp only [mul_inv, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem isUnitMulLaurentMonomial_zpow (hx : ∀ i, x i ≠ 0) (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : Ω} (hf : IsUnitMulLaurentMonomial S x f) (n : ℤ) :
    IsUnitMulLaurentMonomial S x (f ^ n) := by
  have hn : ∀ m : ℕ, IsUnitMulLaurentMonomial S x (f ^ m) := by
    intro m
    induction m with
    | zero => simpa using isUnitMulLaurentMonomial_of_norm_eq_one (x := x) (one_mem S) norm_one
    | succ m ih =>
      rw [pow_succ]
      exact isUnitMulLaurentMonomial_mul hx ih hf
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hn m
  · rw [zpow_neg, zpow_natCast]
    exact isUnitMulLaurentMonomial_inv hinv (hn m)

theorem isUnitMulLaurentMonomial_prod (hx : ∀ i, x i ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, IsUnitMulLaurentMonomial S x (f i)) :
    IsUnitMulLaurentMonomial S x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitMulLaurentMonomial_of_norm_eq_one (x := x) (one_mem S) norm_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitMulLaurentMonomial_mul hx (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isUnitMulLaurentMonomial_of_div_monomial_mem (hx : ∀ i, x i ≠ 0) {z : Ω} (e : Fin r → ℤ) (hz : z / ∏ l, x l ^ e l ∈ S)
    (h1 : ‖z / ∏ l, x l ^ e l‖ = 1) : IsUnitMulLaurentMonomial S x z := by
  refine ⟨_, hz, h1, e, ?_⟩
  have hM : ∏ l, x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hx l)
  rw [div_mul_cancel₀ _ hM]
end

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords
