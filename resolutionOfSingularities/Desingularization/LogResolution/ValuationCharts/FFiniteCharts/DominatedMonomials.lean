import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDivisibility
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem laurentMonomial_sum {ι κ : Type} [Fintype ι] {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (s : Finset κ)
    (A : κ → ι → ℤ) : laurentMonomial u (∑ j ∈ s, A j) = ∏ j ∈ s, laurentMonomial u (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentMonomial_add hu, ih]

variable {C C' : ValuationChart w K}

theorem exists_unit_mul_laurentMonomial_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') :
    ∃ (e : Fin C.r → Ω) (A : Fin C.r → Fin C'.r → ℤ), (∀ i, e i ∈ C'.R ∧ w (e i) = 1) ∧
      (∀ i j, 0 ≤ A i j) ∧ ∀ i, C.x i = e i * laurentMonomial C'.x (A i) := by
  choose e he he1 A hA using hLE.2
  refine ⟨e, A, fun i => ⟨he i, he1 i⟩, fun i j => exponent_nonneg_of_prod_mem C' hC (A i) ?_ j, hA⟩
  have : laurentMonomial C'.x (A i) = (e i)⁻¹ * C.x i := by
    rw [hA i, inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one (he1 i))]
    rfl
  show laurentMonomial C'.x (A i) ∈ C'.R
  rw [this]
  exact mul_mem (C'.inv_mem (he i) (he1 i)) (hLE.centerRing_le (C.x_mem i).1)

theorem inj {e : Fin C.r → Ω} {A : Fin C.r → Fin C'.r → ℤ} (he1 : ∀ i, w (e i) = 1)
    (hA : ∀ i, C.x i = e i * laurentMonomial C'.x (A i)) (v : Fin C.r → ℤ) (hv : ∀ j, ∑ i, v i * A i j = 0) :
    v = 0 := by
  apply C.valIndep.2
  have hx : ∀ i, w (C.x i) = w (laurentMonomial C'.x (A i)) := fun i => by rw [hA i, map_mul, he1 i, one_mul]
  have hsum : (∑ i, v i • A i) = 0 := by
    funext j
    simp [Finset.sum_apply, hv j]
  calc ∏ i, w (C.x i) ^ v i = ∏ i, w (laurentMonomial C'.x (A i)) ^ v i := by simp_rw [hx]
    _ = w (∏ i, laurentMonomial C'.x (A i) ^ v i) := by rw [map_prod]; simp [map_zpow₀]
    _ = w (laurentMonomial C'.x (∑ i, v i • A i)) := by
      congr 1
      rw [laurentMonomial_sum C'.monomialCoords_ne_zero]
      exact Finset.prod_congr rfl fun i _ => (laurentMonomial_zsmul _ _).symm
    _ = 1 := by rw [hsum, laurentMonomial_zero, map_one]

theorem exists_exponent_ne_zero {e : Fin C.r → Ω} {A : Fin C.r → Fin C'.r → ℤ} (he1 : ∀ i, w (e i) = 1)
    (hA : ∀ i, C.x i = e i * laurentMonomial C'.x (A i)) (j : Fin C'.r) : ∃ i, A i j ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  classical
  have hr : C.r = C'.r := by rw [C.r_eq, C'.r_eq]
  let M : Matrix (Fin C.r) (Fin C.r) ℤ := Matrix.of fun i l => A i (Fin.cast hr l)
  have hdet : M.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.cast hr.symm j) (fun i => by simp [M, hc i])
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  apply hv0
  apply inj he1 hA v
  intro l
  have := congrFun hv (Fin.cast hr.symm l)
  simpa [Matrix.vecMul, dotProduct, M] using this

theorem prod_div_prod_mem_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') :
    (∏ i, C.x i) / ∏ j, C'.x j ∈ C'.R := by
  obtain ⟨e, A, he, hA0, hA⟩ := exists_unit_mul_laurentMonomial_of_isDominatedBy hC hLE
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ i, A i := ⟨_, rfl⟩
  have hS : ∀ j, 1 ≤ S j := by
    intro j
    obtain ⟨i, hi⟩ := exists_exponent_ne_zero (fun i => (he i).2) hA j
    have h1 : A i j ≤ S j := by
      rw [hSdef, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => A i j) (fun i _ => hA0 i j) (Finset.mem_univ i)
    have := hA0 i j
    omega
  have hprod : (∏ i, C.x i) = (∏ i, e i) * laurentMonomial C'.x S := by
    rw [hSdef, laurentMonomial_sum C'.monomialCoords_ne_zero, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hA i
  have hx' : (∏ j, C'.x j) = laurentMonomial C'.x (fun _ => 1) := by simp [laurentMonomial]
  have hS' : laurentMonomial C'.x S = laurentMonomial C'.x (S - fun _ => 1) * laurentMonomial C'.x (fun _ => 1) := by
    rw [← laurentMonomial_add C'.monomialCoords_ne_zero, sub_add_cancel]
  rw [hprod, hx', hS', ← mul_assoc, mul_div_cancel_right₀ _ (laurentMonomial_ne_zero C'.monomialCoords_ne_zero _)]
  refine mul_mem (prod_mem fun i _ => (he i).1) (laurentMonomial_mem (fun j => (C'.x_mem j).1) fun j => ?_)
  have := hS j
  simp only [Pi.sub_apply]
  omega

theorem isMultipleOfFullMonomial_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') {ψ : Ω} (h : C.IsMultipleOfFullMonomial ψ) : C'.IsMultipleOfFullMonomial ψ := by
  have hP : (∏ i, C.x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.monomialCoords_ne_zero i
  have hP' : (∏ j, C'.x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => C'.monomialCoords_ne_zero j
  have : ψ / ∏ j, C'.x j = ψ / (∏ i, C.x i) * ((∏ i, C.x i) / ∏ j, C'.x j) := by
    field_simp
  unfold ValuationChart.IsMultipleOfFullMonomial
  rw [this]
  exact mul_mem (hLE.centerRing_le h) (prod_div_prod_mem_of_isDominatedBy hC hLE)

theorem isAdaptedMonomial_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') {ψ : Ω} (h : C.IsAdaptedMonomial ψ) : C'.IsAdaptedMonomial ψ :=
  ⟨hLE.isMonomial h.1, fun h1 => hLE.centerRing_le (h.2.1 h1), fun h1 => isMultipleOfFullMonomial_of_isDominatedBy hC hLE (h.2.2 h1)⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility

theorem monomialProperties_of_coordIdealIsPrime {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hC : CoordIdealIsPrime k Ω w) : MonomialProperties k Ω w := by
  intro K C
  exact ⟨fun a h i => exponent_nonneg_of_prod_mem C hC a h i, fun f hf g hg h => isMonomial_of_mul C hC hf hg h,
    fun b hb h => exists_prod_monomialCoords_pow_div_mem C hC hb h, fun C' hLE => ⟨fun ψ => isMultipleOfFullMonomial_of_isDominatedBy hC hLE, fun ψ => isAdaptedMonomial_of_isDominatedBy hC hLE⟩⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
