import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
import Mathlib.FieldTheory.Relrank
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.MinimalDegreeDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_eq_one_of_sub_lt_one {x y : Ω} (hx : w x = 1) (h : w (y - x) < 1) : w y = 1 := by
  rw [Valuation.map_eq_of_sub_lt w (by rwa [hx]), hx]

theorem valuation_le_one_of_sub_lt_one {x y : Ω} (hx : w x ≤ 1) (h : w (y - x) < 1) : w y ≤ 1 := by
  have := Valuation.map_add w (y - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le hx)

theorem isIntegral_and_natDegree_minpoly_le {F : IntermediateField k Ω} {B : Subalgebra k Ω} (hBF : B ≤ F.toSubalgebra)
    {G : Polynomial Ω} {θ : Ω} (hm : G.Monic) (hc : ∀ i, G.coeff i ∈ B) (h0 : G.eval θ = 0) :
    IsIntegral F θ ∧ (minpoly F θ).natDegree ≤ G.natDegree := by
  have hlift : G ∈ Polynomial.lifts (algebraMap F Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n
    exact ⟨⟨G.coeff n, hBF (hc n)⟩, rfl⟩
  obtain ⟨GF, hLiftMap, hdeg, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hm
  have hae : Polynomial.aeval θ GF = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hLiftMap, h0]
  refine ⟨⟨GF, hmon, hae⟩, ?_⟩
  rw [← hdeg]
  exact Polynomial.natDegree_le_natDegree (minpoly.min F θ hmon hae)

theorem relfinrank_eq_natDegree_minpoly {F N : IntermediateField k Ω} {θ : Ω} (h : F ≤ N)
    (hN : N = F ⊔ IntermediateField.adjoin k {θ}) (hθ : IsIntegral F θ) :
    relfinrank F N = (minpoly F θ).natDegree := by
  have e : extendScalars h = IntermediateField.adjoin F {θ} := by
    apply IntermediateField.restrictScalars_injective k
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, hN]
  rw [relfinrank_eq_finrank_of_le h, e, IntermediateField.adjoin.finrank hθ]

theorem le_adjoin_of_natDegree_le_minpoly {K : IntermediateField k Ω} {B : Subalgebra k Ω} {G : Polynomial Ω} {θ : Ω}
    (hBK : B ≤ K.toSubalgebra)
    (hK : K ≤ IntermediateField.adjoin k (B : Set Ω) ⊔ IntermediateField.adjoin k {θ})
    (hm : G.Monic) (hc : ∀ i, G.coeff i ∈ B) (h0 : G.eval θ = 0)
    (hmin : G.natDegree ≤ (minpoly K θ).natDegree) :
    K ≤ IntermediateField.adjoin k (B : Set Ω) := by
  set L := IntermediateField.adjoin k (B : Set Ω) with hL
  have hLK : L ≤ K := IntermediateField.adjoin_le_iff.2 (fun x hx => hBK hx)
  have hBL : B ≤ L.toSubalgebra := fun x hx => IntermediateField.subset_adjoin k _ hx
  obtain ⟨hθL, hdL⟩ := isIntegral_and_natDegree_minpoly_le hBL hm hc h0
  obtain ⟨hθK, -⟩ := isIntegral_and_natDegree_minpoly_le hBK hm hc h0
  set M := L ⊔ IntermediateField.adjoin k {θ} with hM
  have hθM : θ ∈ M := (le_sup_right : IntermediateField.adjoin k {θ} ≤ M)
    (IntermediateField.mem_adjoin_simple_self k θ)
  have hKM' : M = K ⊔ IntermediateField.adjoin k {θ} :=
    le_antisymm (sup_le (hLK.trans le_sup_left) le_sup_right) (sup_le hK le_sup_right)
  have h1 := relfinrank_eq_natDegree_minpoly (le_sup_left : L ≤ M) rfl hθL
  have h2 := relfinrank_eq_natDegree_minpoly hK hKM' hθK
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

theorem residueIndependent_of_sub_lt_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {s : ℕ}
    {W W1 : Fin s → Ω} (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1)
    (h : Desingularization.AlgebraicIndependentResidues k w W) : Desingularization.AlgebraicIndependentResidues k w W1 := by
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_surjective_residue_algHom hw
  let V : Fin s → valuationSubalgebra hw := fun l => ⟨W l, hW l⟩
  let V1 : Fin s → valuationSubalgebra hw := fun l => ⟨W1 l, valuation_le_one_of_sub_lt_one (hW l) (hc l)⟩
  have hρV : (fun l => ρ (V1 l)) = fun l => ρ (V l) := by
    funext l; rw [← sub_eq_zero, ← map_sub, hρ]; exact hc l
  have e1 := resIndep_iff_algebraicIndependent_residue hw ρ hρ V
  have e2 := resIndep_iff_algebraicIndependent_residue hw ρ hρ V1
  exact e2.2 (hρV ▸ e1.1 h)

theorem residueSeparableOver_of_sub_lt_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {s : ℕ}
    {W W1 : Fin s → Ω} (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1)
    {R R' : Subalgebra k Ω} (hRR : R ≤ R') (hR' : ∀ f ∈ R', w f ≤ 1)
    (h : ResidueSeparableOver w R' W) : ResidueSeparableOver w R W1 := by
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_surjective_residue_algHom hw
  let V : Fin s → valuationSubalgebra hw := fun l => ⟨W l, hW l⟩
  let V1 : Fin s → valuationSubalgebra hw := fun l => ⟨W1 l, valuation_le_one_of_sub_lt_one (hW l) (hc l)⟩
  have hρV : (fun l => ρ (V1 l)) = fun l => ρ (V l) := by
    funext l; rw [← sub_eq_zero, ← map_sub, hρ]; exact hc l
  have hR'v : R' ≤ valuationSubalgebra hw := fun f hf => hR' f hf
  have hRv : R ≤ valuationSubalgebra hw := hRR.trans hR'v
  have e1 := (residueSeparableOver_iff hw ρ hρ hR'v V).1 h
  refine (residueSeparableOver_iff hw ρ hρ hRv V1).2 fun f hf => ?_
  rw [hρV]
  exact e1 f (hRR hf)

theorem div_eval_mem_localizationAtCenterSubalgebra_sup_adjoin {B : Subalgebra k Ω} {G a b : Polynomial Ω} {θ₀ θ θj : Ω}
    (hH : IsHenselianRoot w B G θ₀ θ) (hE1 : ∀ f ∈ localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {θ}), w f ≤ 1)
    (ha : ∀ i, a.coeff i ∈ localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {θ}))
    (hb : ∀ i, b.coeff i ∈ localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {θ}))
    (hθj : θj ∈ localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {θ})) (h1 : w (θj - θ) < 1)
    (hab : a.eval θj / b.eval θj ∈ localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {θ}))
    (hGb : G.eval θj / b.eval θj ^ 2 ∈ localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {θ}))
    (hu : w (b.eval θ / b.eval θj) = 1) :
    a.eval θ / b.eval θ ∈ localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {θ}) := by
  set E := localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {θ}) with hE
  have hBE : B ≤ E := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  have hθE : θ ∈ E := le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k {θ} ≤ B ⊔ _)
    (Algebra.subset_adjoin rfl))
  obtain ⟨e, he, he1, hGe⟩ := hH.exists_unit_eval_eq_sub_mul hBE hE1 hθE hθj h1
  have hbj : b.eval θj ≠ 0 := by
    intro h; rw [h, div_zero, map_zero] at hu; exact zero_ne_one hu
  have hne : e ≠ 0 := by intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  set c := -(G.eval θj / b.eval θj ^ 2) * e⁻¹ with hcdef
  have hc : c ∈ E := mul_mem (neg_mem hGb) (inv_mem_localizationAtCenterSubalgebra he he1)
  have hθ : θ - θj = c * b.eval θj ^ 2 := by
    rw [hcdef, hGe]; field_simp; ring
  obtain ⟨qb, hqb, hbq⟩ := exists_eval_sub_eq_mul hb hθE hθj
  obtain ⟨qa, hqa, haq⟩ := exists_eval_sub_eq_mul ha hθE hθj
  have hbjE : b.eval θj ∈ E := eval_mem hb hθj
  set u := b.eval θ / b.eval θj with hudef
  have hu' : u = 1 + c * b.eval θj * qb := by
    rw [hudef, div_eq_iff hbj]
    have : b.eval θ = b.eval θj + c * b.eval θj ^ 2 * qb := by rw [← hθ]; linear_combination hbq
    rw [this]; ring
  have huE : u ∈ E := by
    rw [hu']; exact add_mem (one_mem _) (mul_mem (mul_mem hc hbjE) hqb)
  have hune : u ≠ 0 := by intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
  have hbθ : b.eval θ = u * b.eval θj := by rw [hudef, div_mul_cancel₀ _ hbj]
  have haθ : a.eval θ = a.eval θj + c * b.eval θj ^ 2 * qa := by
    rw [← hθ]; linear_combination haq
  have key : a.eval θ / b.eval θ = (a.eval θj / b.eval θj + c * b.eval θj * qa) * u⁻¹ := by
    rw [hbθ, haθ]; field_simp
  rw [key]
  exact mul_mem (add_mem hab (mul_mem (mul_mem hc hbjE) hqa)) (inv_mem_localizationAtCenterSubalgebra huE hu)

end Desingularization.SemistableReduction.Charts.MinimalDegreeDescent
