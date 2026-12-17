import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.Charts.NewtonIteration
open IntermediateField Polynomial
open scoped NNReal

universe u
noncomputable section
open Classical
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts.MinimalDescent
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K K' : IntermediateField k Ω} {A : Subalgebra (valuationRing k w) Ω} {G : Polynomial Ω} {θ₀ θ : Ω}

def coeff (p : Polynomial Ω) : Finset Ω := (Finset.range (p.natDegree + 1)).image p.coeff

theorem coeff_mem_of_coeff_mem {S : Subalgebra (valuationRing k w) Ω} {p : Polynomial Ω} (h : ∀ x ∈ coeff p, x ∈ S) (i : ℕ) :
    p.coeff i ∈ S := by
  by_cases hi : i ≤ p.natDegree
  · exact h _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    exact zero_mem _

theorem coeff_mem {S : Set Ω} {p : Polynomial Ω} (h : ∀ i, p.coeff i ∈ S) : ∀ x ∈ coeff p, x ∈ S := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact h i

theorem derivative_coeff_mem {S : Subalgebra (valuationRing k w) Ω} {p : Polynomial Ω} (h : ∀ i, p.coeff i ∈ S) (i : ℕ) :
    (derivative p).coeff i ∈ S := by
  rw [Polynomial.coeff_derivative]
  exact mul_mem (h _) (add_mem (natCast_mem S i) (one_mem S))

theorem eval_mem_field {F : IntermediateField k Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ F) {a : Ω}
    (ha : a ∈ F) : P.eval a ∈ F := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem ha i)

theorem newton_denominator (hH : henselRoot w A G θ₀ θ) (C' : MonomialChart w K') (hAR : A ≤ C'.R)
    {D : Subalgebra (valuationRing k w) Ω} (hAD : A ≤ D) (hD : ∀ f, f ∈ D ↔ C'.HasDenominatorsIn A f) (j : ℕ) :
    newtonPolygon G θ₀ j ∈ D := by
  have hR1 : ∀ f ∈ C'.R, w f ≤ 1 := fun f hf => C'.le_one hf
  have hA1 : ∀ f ∈ A, w f ≤ 1 := fun f hf => hR1 f (hAR hf)
  induction j with
  | zero => exact hAD hH.2.2.1
  | succ j ih =>
    rw [newtonPolygon]
    have hθjR : newtonPolygon G θ₀ j ∈ C'.R := hH.newton_mem hAR hR1 C'.center_baseRing j
    have hGd : C'.HasDenominatorsIn A (G.eval (newtonPolygon G θ₀ j)) := (hD _).1 (eval_mem (fun i => hAD (hH.2.1 i)) ih)
    have hG'd : C'.HasDenominatorsIn A ((derivative G).eval (newtonPolygon G θ₀ j)) :=
      (hD _).1 (eval_mem (derivative_coeff_mem (fun i => hAD (hH.2.1 i))) ih)
    have hmono : C'.monomial ((derivative G).eval (newtonPolygon G θ₀ j)) :=
      C'.isMonomial_unit (eval_mem (derivative_coeff_mem (fun i => hAR (hH.2.1 i))) hθjR) (hH.newton_le hA1 j).2
    exact sub_mem ih ((hD _).2 (hGd.div hG'd hmono))

theorem approximation_bound (hM : IsMonomialValuation k Ω w) (hAK : ∀ f ∈ A, f ∈ K) (hH : henselRoot w A G θ₀ θ)
    (C' : MonomialChart w K') (hDen : C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {θ})) (hIF : C'.IsContainedInFull (G.eval θ₀)) :
    ∃ B1 : Subalgebra (valuationRing k w) Ω, B1.FG ∧ (∀ f ∈ B1, f ∈ K) ∧ B1 ≤ C'.R ∧ henselRoot w B1 G θ₀ θ ∧
      C'.R = center w (B1 ⊔ Algebra.adjoin (valuationRing k w) {θ}) ∧ ∀ f ∈ B1, C'.HasDenominatorsIn A f := by
  obtain ⟨hAR, hθR, -, -⟩ := valuation_properties hH C' hDen hIF
  have hR1 : ∀ f ∈ C'.R, w f ≤ 1 := fun f hf => C'.le_one hf
  have hA1 : ∀ f ∈ A, w f ≤ 1 := fun f hf => hR1 f (hAR hf)
  obtain ⟨B', hB'aff, hR'⟩ := C'.exists_isAffine
  obtain ⟨S, hS⟩ := hB'aff.1
  have hSR : ∀ g ∈ S, g ∈ C'.R := fun g hg => by
    rw [hR']; apply le_center B'; rw [← hS]; exact Algebra.subset_adjoin hg
  have hP := fun g (hg : g ∈ S) => polynomial_bound_ge hM hH C' hDen hIF (hSR g hg)
  choose! a b j ha hb hgab hu hmono hab hGb using hP
  obtain ⟨D, hAD, hD⟩ := C'.exists_denominatorAlgebra A
  set T : Finset Ω := insert θ₀ (coeff G ∪ S.biUnion fun g => coeff (a g) ∪ coeff (b g) ∪
    {newtonPolygon G θ₀ (j g), (a g).eval (newtonPolygon G θ₀ (j g)) / (b g).eval (newtonPolygon G θ₀ (j g)),
      G.eval (newtonPolygon G θ₀ (j g)) / (b g).eval (newtonPolygon G θ₀ (j g)) ^ 2}) with hTdef
  have hA3 : ∀ t ∈ A, t ∈ K ∧ t ∈ C'.R ∧ t ∈ D := fun t h => ⟨hAK t h, hAR h, hAD h⟩
  have hT : ∀ t ∈ T, t ∈ K ∧ t ∈ C'.R ∧ t ∈ D := by
    intro t ht
    rw [hTdef] at ht
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton] at ht
    rcases ht with rfl | ht | ⟨g, hg, ht⟩
    · exact hA3 _ hH.2.2.1
    · exact hA3 _ (coeff_mem hH.2.1 t ht)
    · have hθK : newtonPolygon G θ₀ (j g) ∈ K := hH.newton_mem_field hAK (j g)
      have hθR' : newtonPolygon G θ₀ (j g) ∈ C'.R := hH.newton_mem hAR hR1 C'.center_baseRing (j g)
      have hθD : newtonPolygon G θ₀ (j g) ∈ D := newton_denominator hH C' hAR hAD hD (j g)
      have hbK : (b g).eval (newtonPolygon G θ₀ (j g)) ∈ K :=
        eval_mem_field (fun i => hAK _ (hb g hg i)) hθK
      have haK : (a g).eval (newtonPolygon G θ₀ (j g)) ∈ K :=
        eval_mem_field (fun i => hAK _ (ha g hg i)) hθK
      have hGK : G.eval (newtonPolygon G θ₀ (j g)) ∈ K :=
        eval_mem_field (fun i => hAK _ (hH.2.1 i)) hθK
      have hbD : C'.HasDenominatorsIn A ((b g).eval (newtonPolygon G θ₀ (j g))) :=
        (hD _).1 (eval_mem (fun i => hAD (hb g hg i)) hθD)
      have haD : C'.HasDenominatorsIn A ((a g).eval (newtonPolygon G θ₀ (j g))) :=
        (hD _).1 (eval_mem (fun i => hAD (ha g hg i)) hθD)
      have hGD : C'.HasDenominatorsIn A (G.eval (newtonPolygon G θ₀ (j g))) :=
        (hD _).1 (eval_mem (fun i => hAD (hH.2.1 i)) hθD)
      rcases ht with (ht | ht) | rfl | rfl | rfl
      · exact hA3 _ (coeff_mem (ha g hg) t ht)
      · exact hA3 _ (coeff_mem (hb g hg) t ht)
      · exact ⟨hθK, hθR', hθD⟩
      · exact ⟨div_mem haK hbK, hab g hg, (hD _).2 (haD.div hbD (hmono g hg))⟩
      · exact ⟨div_mem hGK (pow_mem hbK 2), hGb g hg,
          (hD _).2 (hGD.div ((hD _).1 (pow_mem ((hD _).2 hbD) 2)) ((hmono g hg).pow 2))⟩
  set B1 := Algebra.adjoin (valuationRing k w) (T : Set Ω) with hB1
  have hGensMemAdjoin : ∀ t ∈ T, t ∈ B1 := fun t ht => Algebra.subset_adjoin ht
  have hB1K : ∀ f ∈ B1, f ∈ K := fun f hf =>
    (Algebra.adjoin_le (S := K.toSubalgebra.restrictScalars (valuationRing k w)) (fun t ht => (hT t ht).1)) hf
  have hB1R : B1 ≤ C'.R := Algebra.adjoin_le (fun t ht => (hT t ht).2.1)
  have hB1D : B1 ≤ D := Algebra.adjoin_le (fun t ht => (hT t ht).2.2)
  have hGB : ∀ i, G.coeff i ∈ B1 := coeff_mem_of_coeff_mem (fun x hx => hGensMemAdjoin x (by
    rw [hTdef]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
  have hTg : ∀ g ∈ S, ∀ x, (x ∈ coeff (a g) ∨ x ∈ coeff (b g) ∨ x = newtonPolygon G θ₀ (j g) ∨
      x = (a g).eval (newtonPolygon G θ₀ (j g)) / (b g).eval (newtonPolygon G θ₀ (j g)) ∨
      x = G.eval (newtonPolygon G θ₀ (j g)) / (b g).eval (newtonPolygon G θ₀ (j g)) ^ 2) → x ∈ B1 := by
    intro g hg x hx
    apply hGensMemAdjoin
    rw [hTdef]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
    right; right; exact ⟨g, hg, by tauto⟩
  have hH1 : henselRoot w B1 G θ₀ θ :=
    ⟨hH.1, hGB, hGensMemAdjoin θ₀ (by rw [hTdef]; exact Finset.mem_insert_self _ _), hH.2.2.2.1, hH.2.2.2.2.1,
      hH.2.2.2.2.2⟩
  have hEle : center w (B1 ⊔ Algebra.adjoin (valuationRing k w) {θ}) ≤ C'.R := by
    calc center w (B1 ⊔ Algebra.adjoin (valuationRing k w) {θ}) ≤ center w C'.R :=
          center_mono (sup_le hB1R (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθR)))
      _ = C'.R := C'.center_baseRing
  have hBE : ∀ x ∈ B1, x ∈ center w (B1 ⊔ Algebra.adjoin (valuationRing k w) {θ}) := fun x hx =>
    le_center _ ((le_sup_left : B1 ≤ B1 ⊔ Algebra.adjoin (valuationRing k w) {θ}) hx)
  refine ⟨B1, Subalgebra.fg_adjoin_finset T, hB1K, hB1R, hH1, le_antisymm ?_ hEle,
    fun f hf => (hD f).1 (hB1D hf)⟩
  rw [hR']
  apply center_le_center
  rw [← hS]
  refine Algebra.adjoin_le (fun g hg => ?_)
  rw [hgab g hg]
  exact exists_polynomial_bound hH1 (fun f hf => hR1 f (hEle hf))
    (fun i => hBE _ (coeff_mem_of_coeff_mem (fun x hx => hTg g hg x (Or.inl hx)) i))
    (fun i => hBE _ (coeff_mem_of_coeff_mem (fun x hx => hTg g hg x (Or.inr (Or.inl hx))) i))
    (hBE _ (hTg g hg _ (by tauto))) (newton_iterate_close hH hA1 _)
    (hBE _ (hTg g hg _ (by tauto))) (hBE _ (hTg g hg _ (by tauto))) (hu g hg)

end Desingularization.SemistableReduction.RegularModels.ValuationCharts.MinimalDescent
