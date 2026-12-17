import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangeAndTaylorPrinciples
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace MonomialDenominatorDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem updateCoord_self {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.CoordinateIndex) (z : Ω) : updateCoord S i z i = z := by
  unfold updateCoord; simp

theorem updateCoord_of_ne {l : IntermediateField k Ω} (S : MonomialChart w l) {i j : S.CoordinateIndex} (z : Ω) (h : j ≠ i) :
    updateCoord S i z j = S.coordinates j := by
  unfold updateCoord; simp [h]

theorem boundaryScaleAt_eq_self_or_eq_one {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.CoordinateIndex) (z : Ω) :
    (boundaryScaleAt S i z = z ∧ ∃ j, i = Sum.inl j) ∨ (boundaryScaleAt S i z = 1 ∧ ∀ j, i ≠ Sum.inl j) := by
  rcases i with j | j
  · exact Or.inl ⟨rfl, j, rfl⟩
  · exact Or.inr ⟨rfl, fun _ h => by cases h⟩

theorem boundaryScaleAt_inl {l : IntermediateField k Ω} (S : MonomialChart w l) (j : Fin S.r) (z : Ω) :
    boundaryScaleAt S (Sum.inl j) z = z := rfl

theorem centerSubalgebra_le_localRing {K : IntermediateField k Ω} (C : MonomialChart w K) {B : Subalgebra k Ω} (h : B ≤ C.R) :
    localizationAtCenterSubalgebra w B ≤ C.R :=
  (localizationAtCenterSubalgebra_mono (w := w) h).trans C.localizationAtCenterSubalgebra_localRing.le

theorem hasMonomialDenominator_of_mem_adjoin {K : IntermediateField k Ω} (C : MonomialChart w K) (A : Subalgebra k Ω) {s : Set Ω}
    (h : ∀ z ∈ s, C.HasMonomialDenominator A z) : ∀ f ∈ Algebra.adjoin k s, C.HasMonomialDenominator A f := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_subalgebra_hasMonomialDenominator_iff C A
  intro f hf
  exact (hD f).1 (Algebra.adjoin_le (fun z hz => (hD z).2 (h z hz)) hf)

theorem hasMonomialDenominator_of_mem_sup {K : IntermediateField k Ω} (C : MonomialChart w K) (A B B' : Subalgebra k Ω)
    (h : ∀ f ∈ B, C.HasMonomialDenominator A f) (h' : ∀ f ∈ B', C.HasMonomialDenominator A f) : ∀ f ∈ B ⊔ B', C.HasMonomialDenominator A f := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_subalgebra_hasMonomialDenominator_iff C A
  intro f hf
  have hle : B ⊔ B' ≤ D :=
    sup_le (fun z hz => (hD z).2 (h z hz)) (fun z hz => (hD z).2 (h' z hz))
  exact (hD f).1 (hle hf)

theorem hasMonomialDenominator_sub {K : IntermediateField k Ω} (C : MonomialChart w K) {A : Subalgebra k Ω} {f g : Ω}
    (hf : C.HasMonomialDenominator A f) (hg : C.HasMonomialDenominator A g) : C.HasMonomialDenominator A (f - g) := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_subalgebra_hasMonomialDenominator_iff C A
  exact (hD _).1 (sub_mem ((hD f).2 hf) ((hD g).2 hg))

theorem isAffineModel_adjoin (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {s : Set Ω} (hs : s.Finite) (h1 : ∀ z ∈ s, w z ≤ 1) :
    IsAffineModel w (IntermediateField.adjoin k s) (Algebra.adjoin k s) :=
  ⟨Subalgebra.fg_def.2 ⟨s, hs, rfl⟩, IntegerSubalgebra.valuation_le_one_of_mem_adjoin hw h1,
   IntegerSubalgebra.mem_iff_exists_div_iff_adjoin_eq.2 (IntegerSubalgebra.intermediateFieldAdjoin_algebraAdjoin s)⟩

theorem eval_mem_of_coeff_mem {L : IntermediateField k Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ L) {z : Ω}
    (hz : z ∈ L) : P.eval z ∈ L := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (hP n) (pow_mem hz n)

theorem coeff_hasseDeriv_mem_of_coeff_mem {L : IntermediateField k Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ L)
    (m n : ℕ) : (hasseDeriv m P).coeff n ∈ L := by
  rw [hasseDeriv_coeff]
  exact mul_mem (IntermediateField.natCast_mem L _) (hP _)

theorem coeff_derivative_mem_of_coeff_mem {L : IntermediateField k Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ L)
    (n : ℕ) : (derivative P).coeff n ∈ L := by
  rw [coeff_derivative]
  exact mul_mem (hP _) (add_mem (IntermediateField.natCast_mem L _) (one_mem L))

theorem isMonomial_of_localRing_le {l K : IntermediateField k Ω} {S : MonomialChart w l} {C : MonomialChart w K} (hR : S.R ≤ C.R)
    (hx : ∀ j, C.IsMonomial (S.x j)) {a : Ω} (ha : S.IsMonomial a) : C.IsMonomial a :=
  MonomialChart.IsMonomial.of_localRing_le hR hx ha

theorem coeff_specializeCoeffs_mem {ι : Type} (G : (MvPolynomial ι k)[X]) (t : ι → Ω) (R : Subalgebra k Ω)
    (ht : ∀ j, t j ∈ R) (n : ℕ) : (specializeCoeffs G t).coeff n ∈ R := by
  unfold specializeCoeffs
  rw [coeff_map]
  have h : Algebra.adjoin k (Set.range t) ≤ R :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact ht j)
  apply h
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G.coeff n, rfl⟩

end MonomialDenominatorDescent
end Desingularization.SemistableReduction.GoodCharts
