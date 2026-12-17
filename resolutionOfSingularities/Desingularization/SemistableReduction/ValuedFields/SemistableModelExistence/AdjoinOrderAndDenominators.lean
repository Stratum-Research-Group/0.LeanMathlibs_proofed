import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace Denominators
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem update_apply_self {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (z : Ω) : update S i z (some i) = z := by
  unfold update; simp

theorem update_apply_ne {l : IntermediateField k Ω} (S : MonomialChart w l) {i j : S.Index} (z : Ω) (h : j ≠ i) :
    update S i z (some j) = S.parameter j := by
  unfold update; simp [h]

theorem update_none {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (z : Ω) : update S i z none = centerCoordinateAt S i z := by
  unfold update; simp

theorem orderAt_cases {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (z : Ω) :
    (valuationAt S i z = z ∧ ∃ j, i = Sum.inl j) ∨ (valuationAt S i z = 1 ∧ ∀ j, i ≠ Sum.inl j) := by
  rcases i with j | j
  · exact Or.inl ⟨rfl, j, rfl⟩
  · exact Or.inr ⟨rfl, fun _ h => by cases h⟩

theorem orderAt_inl {l : IntermediateField k Ω} (S : MonomialChart w l) (j : Fin S.r) (z : Ω) :
    valuationAt S (Sum.inl j) z = z := rfl

theorem center_le_ring {K : IntermediateField k Ω} (C : MonomialChart w K) {B : Subalgebra (valuationRing k w) Ω} (h : B ≤ C.R) :
    center w B ≤ C.R :=
  (center_mono (w := w) h).trans C.center_baseRing.le

theorem hasDenominatorIn_adjoin {K : IntermediateField k Ω} (C : MonomialChart w K) (A : Subalgebra (valuationRing k w) Ω) {s : Set Ω}
    (h : ∀ z ∈ s, C.HasDenominatorsIn A z) : ∀ f ∈ Algebra.adjoin (valuationRing k w) s, C.HasDenominatorsIn A f := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_denominatorAlgebra C A
  intro f hf
  exact (hD f).1 (Algebra.adjoin_le (fun z hz => (hD z).2 (h z hz)) hf)

theorem hasDenominatorIn_sup {K : IntermediateField k Ω} (C : MonomialChart w K) (A B B' : Subalgebra (valuationRing k w) Ω)
    (h : ∀ f ∈ B, C.HasDenominatorsIn A f) (h' : ∀ f ∈ B', C.HasDenominatorsIn A f) : ∀ f ∈ B ⊔ B', C.HasDenominatorsIn A f := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_denominatorAlgebra C A
  intro f hf
  exact (hD f).1 ((show B ⊔ B' ≤ D from
    sup_le (fun z hz => (hD z).2 (h z hz)) (fun z hz => (hD z).2 (h' z hz))) hf)

theorem hasDenominatorIn_sub {K : IntermediateField k Ω} (C : MonomialChart w K) {A : Subalgebra (valuationRing k w) Ω} {f g : Ω}
    (hf : C.HasDenominatorsIn A f) (hg : C.HasDenominatorsIn A g) : C.HasDenominatorsIn A (f - g) := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_denominatorAlgebra C A
  exact (hD _).1 (sub_mem ((hD f).2 hf) ((hD g).2 hg))

theorem isAffine_adjoin {s : Set Ω} (hs : s.Finite) (h1 : ∀ z ∈ s, w z ≤ 1) :
    IsAffine w (IntermediateField.adjoin k s) (Algebra.adjoin (valuationRing k w) s) :=
  ⟨Subalgebra.fg_def.2 ⟨s, hs, rfl⟩, ValuationSubringAdjoin.adjoin_le_one h1,
   ValuationSubringAdjoin.isFractionRing_iff.2 (ValuationSubringAdjoin.adjoin_algebraAdjoin s)⟩

theorem eval_mem_field {L : IntermediateField k Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ L) {z : Ω}
    (hz : z ∈ L) : P.eval z ∈ L := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (hP n) (pow_mem hz n)

theorem coeff_hasseDeriv_mem {L : IntermediateField k Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ L)
    (m n : ℕ) : (hasseDeriv m P).coeff n ∈ L := by
  rw [hasseDeriv_coeff]
  exact mul_mem (IntermediateField.natCast_mem L _) (hP _)

theorem coeff_derivative_mem {L : IntermediateField k Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ L)
    (n : ℕ) : (derivative P).coeff n ∈ L := by
  rw [coeff_derivative]
  exact mul_mem (hP _) (add_mem (IntermediateField.natCast_mem L _) (one_mem L))

theorem monotone_of_le {l K : IntermediateField k Ω} {S : MonomialChart w l} {C : MonomialChart w K} (hR : S.R ≤ C.R)
    (hx : ∀ j, C.monomial (S.x j)) {a : Ω} (ha : S.monomial a) : C.monomial a :=
  MonomialChart.monomial.of_le hR hx ha

theorem coeff_mem_of_spec {ι : Type} (G : (MvPolynomial (Option ι) (valuationRing k w))[X]) (t : Option ι → Ω)
    (R : Subalgebra (valuationRing k w) Ω)
    (ht : ∀ j, t j ∈ R) (n : ℕ) : (specialization G t).coeff n ∈ R := by
  unfold specialization
  rw [coeff_map]
  have h : Algebra.adjoin (valuationRing k w) (Set.range t) ≤ R :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact ht j)
  apply h
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G.coeff n, rfl⟩

theorem basePointAt_inl {l : IntermediateField k Ω} (S : MonomialChart w l) (ii : Fin S.r) {w₀ U' : Ω}
    (h : S.x ii = w₀ * (1 + U')) (hw₀ : w₀ ≠ 0) : centerCoordinateAt S (Sum.inl ii) w₀ = S.x0 * (1 + U') := by
  classical
  have hP : (∏ j ∈ Finset.univ.erase ii, S.x j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => S.x_ne_zero j
  have hπ : algebraMap k Ω S.π = S.x0 * (S.x ii * ∏ j ∈ Finset.univ.erase ii, S.x j) := by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ ii), S.prod_eq]
  show algebraMap k Ω S.π / (w₀ * ∏ j ∈ Finset.univ.erase ii, S.x j) = _
  rw [hπ, h, div_eq_iff (mul_ne_zero hw₀ hP)]; ring

theorem basePointAt_inr {l : IntermediateField k Ω} (S : MonomialChart w l) (j : Fin S.c ⊕ Fin S.s) (z : Ω) :
    centerCoordinateAt S (Sum.inr j) z = S.x0 := rfl

theorem basePoint_eq {l : IntermediateField k Ω} (S : MonomialChart w l) : S.x0 = algebraMap k Ω S.π / ∏ j, S.x j := by
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun j _ => S.x_ne_zero j), S.prod_eq]

theorem sub_eq_mul_factor {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (q : MvPolynomial (Fin 2) k) (P Q : Fin 2 → A) :
    ∃ V₀ ∈ Algebra.adjoin k (Set.range P ∪ Set.range Q),
      ∃ V₁ ∈ Algebra.adjoin k (Set.range P ∪ Set.range Q),
        MvPolynomial.aeval Q q - MvPolynomial.aeval P q = (Q 0 - P 0) * V₀ + (Q 1 - P 1) * V₁ := by
  have hPm : ∀ p : MvPolynomial (Fin 2) k,
      MvPolynomial.aeval P p ∈ Algebra.adjoin k (Set.range P ∪ Set.range Q) := by
    intro p
    refine Algebra.adjoin_mono Set.subset_union_left ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  have hQm : ∀ j, Q j ∈ Algebra.adjoin k (Set.range P ∪ Set.range Q) :=
    fun j => Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add p q hp hq =>
    obtain ⟨a0, ha0, a1, ha1, hpe⟩ := hp
    obtain ⟨b0, hb0, b1, hb1, hqe⟩ := hq
    refine ⟨a0 + b0, add_mem ha0 hb0, a1 + b1, add_mem ha1 hb1, ?_⟩
    simp only [map_add]
    linear_combination hpe + hqe
  | mul_X p n hp =>
    obtain ⟨a0, ha0, a1, ha1, hpe⟩ := hp
    obtain rfl | rfl : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    · refine ⟨Q 0 * a0 + MvPolynomial.aeval P p, add_mem (mul_mem (hQm 0) ha0) (hPm p), Q 0 * a1,
        mul_mem (hQm 0) ha1, ?_⟩
      simp only [map_mul, MvPolynomial.aeval_X]
      linear_combination (Q 0) * hpe
    · refine ⟨Q 1 * a0, mul_mem (hQm 1) ha0, Q 1 * a1 + MvPolynomial.aeval P p,
        add_mem (mul_mem (hQm 1) ha1) (hPm p), ?_⟩
      simp only [map_mul, MvPolynomial.aeval_X]
      linear_combination (Q 1) * hpe

end Denominators
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
