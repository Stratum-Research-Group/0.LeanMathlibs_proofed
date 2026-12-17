import Desingularization.SemistableReduction.ValuedFields.Charts.NewtonApproximation
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CloseApproximation.CloseElements
import Mathlib.FieldTheory.Relrank
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts.MinimalDescent
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eq_one_of_close {x y : Ω} (hx : w x = 1) (h : w (y - x) < 1) : w y = 1 :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CloseApproximation.eq_one_of_close hx h

theorem isIntegral_of_degree {F : IntermediateField k Ω} {B : Subalgebra (valuationRing k w) Ω} (hBF : ∀ f ∈ B, f ∈ F)
    {G : Polynomial Ω} {θ : Ω} (hm : G.Monic) (hc : ∀ i, G.coeff i ∈ B) (h0 : G.eval θ = 0) :
    IsIntegral F θ ∧ (minpoly F θ).natDegree ≤ G.natDegree := by
  have hlift : G ∈ Polynomial.lifts (algebraMap F Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨G.coeff n, hBF _ (hc n)⟩, rfl⟩
  obtain ⟨GF, hLiftMap, hdeg, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hm
  have hae : Polynomial.aeval θ GF = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hLiftMap, h0]
  refine ⟨⟨GF, hmon, hae⟩, ?_⟩
  rw [← hdeg]
  exact Polynomial.natDegree_le_natDegree (minpoly.min F θ hmon hae)

theorem relfinrank_adjoin {F N : IntermediateField k Ω} {θ : Ω} (h : F ≤ N)
    (hN : N = F ⊔ IntermediateField.adjoin k {θ}) (hθ : IsIntegral F θ) :
    relfinrank F N = (minpoly F θ).natDegree := by
  have e : extendScalars h = IntermediateField.adjoin F {θ} := by
    apply IntermediateField.restrictScalars_injective k
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, hN]
  rw [relfinrank_eq_finrank_of_le h, e, IntermediateField.adjoin.finrank hθ]

theorem le_adjoin_of_degree {K : IntermediateField k Ω} {B : Subalgebra (valuationRing k w) Ω} {G : Polynomial Ω} {θ : Ω}
    (hBK : ∀ f ∈ B, f ∈ K)
    (hK : K ≤ IntermediateField.adjoin k (B : Set Ω) ⊔ IntermediateField.adjoin k {θ})
    (hm : G.Monic) (hc : ∀ i, G.coeff i ∈ B) (h0 : G.eval θ = 0)
    (hmin : G.natDegree ≤ (minpoly K θ).natDegree) :
    K ≤ IntermediateField.adjoin k (B : Set Ω) := by
  set L := IntermediateField.adjoin k (B : Set Ω) with hL
  have hLK : L ≤ K := IntermediateField.adjoin_le_iff.2 (fun x hx => hBK x hx)
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => IntermediateField.subset_adjoin k _ hx
  obtain ⟨hθL, hdL⟩ := isIntegral_of_degree hBL hm hc h0
  obtain ⟨hθK, -⟩ := isIntegral_of_degree hBK hm hc h0
  set M := L ⊔ IntermediateField.adjoin k {θ} with hM
  have hKM' : M = K ⊔ IntermediateField.adjoin k {θ} :=
    le_antisymm (sup_le (hLK.trans le_sup_left) le_sup_right) (sup_le hK le_sup_right)
  have h1 := relfinrank_adjoin (le_sup_left : L ≤ M) rfl hθL
  have h2 := relfinrank_adjoin hK hKM' hθK
  have h3 := relfinrank_mul_relfinrank hLK hK
  have hpos := minpoly.natDegree_pos hθL
  rw [h1, h2] at h3
  have : relfinrank L K = 1 := by
    rcases Nat.lt_or_ge (relfinrank L K) 2 with h | h
    · interval_cases hr : relfinrank L K
      · simp at h3; omega
      · rfl
    · nlinarith
  exact relfinrank_eq_one_iff.1 this

theorem residue_linearIndependent_of_close {s : ℕ}
    {W W1 : Fin s → Ω} (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1)
    (h : IsResidueAlgIndependent k w W) : IsResidueAlgIndependent k w W1 :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CloseApproximation.linearIndependent_residue_of_close hW hc h

theorem residue_separable_of_close {s : ℕ}
    {W W1 : Fin s → Ω} (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1)
    {R R' : Subalgebra (valuationRing k w) Ω} (hRR : R ≤ R') (hR' : ∀ f ∈ R', w f ≤ 1)
    (h : IsResidueFieldSeparableOver w R' W) : IsResidueFieldSeparableOver w R W1 :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CloseApproximation.separable_residue_of_close hW hc hRR hR' h

theorem exists_polynomial_bound {B : Subalgebra (valuationRing k w) Ω} {G a b : Polynomial Ω} {θ₀ θ θj : Ω}
    (hH : henselRoot w B G θ₀ θ) (hE1 : ∀ f ∈ center w (B ⊔ Algebra.adjoin (valuationRing k w) {θ}), w f ≤ 1)
    (ha : ∀ i, a.coeff i ∈ center w (B ⊔ Algebra.adjoin (valuationRing k w) {θ}))
    (hb : ∀ i, b.coeff i ∈ center w (B ⊔ Algebra.adjoin (valuationRing k w) {θ}))
    (hθj : θj ∈ center w (B ⊔ Algebra.adjoin (valuationRing k w) {θ})) (h1 : w (θj - θ) < 1)
    (hab : a.eval θj / b.eval θj ∈ center w (B ⊔ Algebra.adjoin (valuationRing k w) {θ}))
    (hGb : G.eval θj / b.eval θj ^ 2 ∈ center w (B ⊔ Algebra.adjoin (valuationRing k w) {θ}))
    (hu : w (b.eval θ / b.eval θj) = 1) :
    a.eval θ / b.eval θ ∈ center w (B ⊔ Algebra.adjoin (valuationRing k w) {θ}) := by
  set E := center w (B ⊔ Algebra.adjoin (valuationRing k w) {θ}) with hE
  have hBE : B ≤ E := le_sup_left.trans (le_center _)
  have hθE : θ ∈ E := le_center _ ((le_sup_right : Algebra.adjoin (valuationRing k w) {θ} ≤ B ⊔ _)
    (Algebra.subset_adjoin rfl))
  obtain ⟨e, he, he1, hGe⟩ := hH.aeval_eq_zero hBE hE1 hθE hθj h1
  have hbj : b.eval θj ≠ 0 := by
    intro h; rw [h, div_zero, map_zero] at hu; exact zero_ne_one hu
  have hne : e ≠ 0 := by intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  set c := -(G.eval θj / b.eval θj ^ 2) * e⁻¹ with hcdef
  have hc : c ∈ E := mul_mem (neg_mem hGb) (inv_mem_center he he1)
  have hθ : θ - θj = c * b.eval θj ^ 2 := by
    rw [hcdef, hGe]; field_simp; ring
  obtain ⟨qb, hqb, hbq⟩ := exists_eval_sub_eq_mul hb hθE hθj
  obtain ⟨qa, hqa, haq⟩ := exists_eval_sub_eq_mul ha hθE hθj
  have hbjE : b.eval θj ∈ E := eval_mem hb hθj
  set u := b.eval θ / b.eval θj with hudef
  have hu' : u = 1 + c * b.eval θj * qb := by
    rw [hudef, div_eq_iff hbj]
    have : b.eval θ = b.eval θj + c * b.eval θj ^ 2 * qb := by
      rw [← hθ]; linear_combination hbq
    rw [this]; ring
  have huE : u ∈ E := by
    rw [hu']; exact add_mem (one_mem _) (mul_mem (mul_mem hc hbjE) hqb)
  have hbθ : b.eval θ = u * b.eval θj := by rw [hudef, div_mul_cancel₀ _ hbj]
  have haθ : a.eval θ = a.eval θj + c * b.eval θj ^ 2 * qa := by
    rw [← hθ]; linear_combination haq
  have key : a.eval θ / b.eval θ = (a.eval θj / b.eval θj + c * b.eval θj * qa) * u⁻¹ := by
    rw [hbθ, haθ]; field_simp
  rw [key]
  exact mul_mem (add_mem hab (mul_mem (mul_mem hc hbjE) hqa)) (inv_mem_center huE hu)

end Desingularization.SemistableReduction.RegularModels.ValuationCharts.MinimalDescent
