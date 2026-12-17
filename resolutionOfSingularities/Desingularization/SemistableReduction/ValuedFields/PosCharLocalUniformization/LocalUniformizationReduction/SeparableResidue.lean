import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.SeparableResidueChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.SeparableResidueExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {s : ℕ} {W : Fin s → Ω}

noncomputable def BaseValuationRing (w : Valuation Ω ℝ≥0) (W : Fin s → Ω) : Fin s → TameExtensionCompatibility.ResidueReduction.residueField w := fun l => TameExtensionCompatibility.ResidueReduction.residueMap w (W l)

theorem exists_lift (hW : ∀ l, w (W l) ≤ 1) (A : MvPolynomial (Fin s) (TameExtensionCompatibility.ResidueReduction.specialFiberResidueField (w := w) C)) :
    ∃ q : MvPolynomial (Fin s) (valuationRing C w), w (MvPolynomial.aeval W q) ≤ 1 ∧
      TameExtensionCompatibility.ResidueReduction.residueMap w (MvPolynomial.aeval W q) = MvPolynomial.aeval (BaseValuationRing w W) A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc, hc1, hres⟩ := a.2
    refine ⟨MvPolynomial.C ⟨⟨c, hc⟩, (Valuation.mem_integer_iff _ _).2 hc1⟩, ?_, ?_⟩
    · rw [MvPolynomial.aeval_C]; exact hc1
    · rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      exact hres
  | add p q hp hq =>
    obtain ⟨a, ha1, ha⟩ := hp
    obtain ⟨b, hb1, hb⟩ := hq
    refine ⟨a + b, ?_, ?_⟩
    · rw [map_add]; exact (w.map_add _ _).trans (max_le ha1 hb1)
    · rw [map_add, map_add, TameExtensionCompatibility.ResidueReduction.residue_add ha1 hb1, ha, hb]
  | mul_X p l hp =>
    obtain ⟨a, ha1, ha⟩ := hp
    refine ⟨a * MvPolynomial.X l, ?_, ?_⟩
    · rw [map_mul, MvPolynomial.aeval_X]; exact TameExtensionCompatibility.ResidueReduction.le_mul ha1 (hW l)
    · rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, TameExtensionCompatibility.ResidueReduction.residue_mul ha1 (hW l), ha]
      rfl

theorem exists_denominator (c : ℕ → TameExtensionCompatibility.ResidueReduction.residueField w)
    (hc : ∀ n, ∃ A B : MvPolynomial (Fin s) (TameExtensionCompatibility.ResidueReduction.specialFiberResidueField (w := w) C), MvPolynomial.aeval (BaseValuationRing w W) B ≠ 0 ∧
      c n * MvPolynomial.aeval (BaseValuationRing w W) B = MvPolynomial.aeval (BaseValuationRing w W) A) (T : Finset ℕ) :
    ∃ D : MvPolynomial (Fin s) (TameExtensionCompatibility.ResidueReduction.specialFiberResidueField (w := w) C), MvPolynomial.aeval (BaseValuationRing w W) D ≠ 0 ∧
      ∀ n ∈ T, ∃ A : MvPolynomial (Fin s) (TameExtensionCompatibility.ResidueReduction.specialFiberResidueField (w := w) C),
        MvPolynomial.aeval (BaseValuationRing w W) A = MvPolynomial.aeval (BaseValuationRing w W) D * c n := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun n hn => absurd hn (Finset.notMem_empty n)⟩
  | insert m T hm ih =>
    obtain ⟨D, hD, hT⟩ := ih
    obtain ⟨A, B, hB, hAB⟩ := hc m
    refine ⟨D * B, by rw [map_mul]; exact mul_ne_zero hD hB, fun n hn => ?_⟩
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact ⟨D * A, by rw [map_mul, map_mul, ← hAB]; ring⟩
    · obtain ⟨A', hA'⟩ := hT n hn
      exact ⟨A' * B, by rw [map_mul, map_mul, hA']; ring⟩

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {s : ℕ} {W : Fin s → Ω} {θ : Ω}

theorem coe_aeval_lift (A : MvPolynomial (Fin s) (TameExtensionCompatibility.ResidueReduction.specialFiberResidueField (w := w) C)) :
    ((MvPolynomial.aeval (TameExtensionCompatibility.ResidueReduction.weightFunction w C W θ) A : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) : TameExtensionCompatibility.ResidueReduction.residueField w) =
      MvPolynomial.aeval (BaseValuationRing w W) A := by
  change (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ).val _ = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

theorem fractionField_adjoin_eq (y : TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) :
    ∃ A B : MvPolynomial (Fin s) (TameExtensionCompatibility.ResidueReduction.specialFiberResidueField (w := w) C), MvPolynomial.aeval (BaseValuationRing w W) B ≠ 0 ∧
      (((y : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) : TameExtensionCompatibility.ResidueReduction.residueField w)) * MvPolynomial.aeval (BaseValuationRing w W) B = MvPolynomial.aeval (BaseValuationRing w W) A := by
  by_cases hy : (y : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) = 0
  · exact ⟨0, 1, by simp, by rw [hy]; simp⟩
  obtain ⟨a, ha, b, hb, e⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  change (y : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) = MvPolynomial.aeval (TameExtensionCompatibility.ResidueReduction.weightFunction w C W θ) A / MvPolynomial.aeval (TameExtensionCompatibility.ResidueReduction.weightFunction w C W θ) B at e
  have hb0 : (MvPolynomial.aeval (TameExtensionCompatibility.ResidueReduction.weightFunction w C W θ) B : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) ≠ 0 := fun h0 => hy (by rw [e, h0, div_zero])
  refine ⟨A, B, ?_, ?_⟩
  · rw [← coe_aeval_lift (θ := θ)]
    exact fun h0 => hb0 (Subtype.val_injective h0)
  · rw [← coe_aeval_lift (θ := θ), ← coe_aeval_lift (θ := θ)]
    exact congrArg Subtype.val (show (y : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) * MvPolynomial.aeval (TameExtensionCompatibility.ResidueReduction.weightFunction w C W θ) B =
      MvPolynomial.aeval (TameExtensionCompatibility.ResidueReduction.weightFunction w C W θ) A by rw [e, div_mul_cancel₀ _ hb0])
end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ} {x : Fin r → Ω}
  {W : Fin s → Ω} {θ : Ω}

theorem eval_definingPolynomial (q : ℕ → MvPolynomial (Fin s) (valuationRing C w)) (N : ℕ) (f : Ω) :
    ((∑ n ∈ Finset.range N, Polynomial.monomial n (q n)).map (MvPolynomial.aeval W).toRingHom).eval f =
      ∑ n ∈ Finset.range N, MvPolynomial.aeval W (q n) * f ^ n := by
  rw [← Polynomial.coe_mapRingHom, map_sum, Polynomial.eval_finsetSum]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.eval_monomial]
  rfl

theorem eval_derivative_definingPolynomial (q : ℕ → MvPolynomial (Fin s) (valuationRing C w)) (N : ℕ) (f : Ω) :
    (derivative ((∑ n ∈ Finset.range N, Polynomial.monomial n (q n)).map (MvPolynomial.aeval W).toRingHom)).eval f =
      ∑ n ∈ Finset.range N, MvPolynomial.aeval W (q n) * (n : Ω) * f ^ (n - 1) := by
  rw [← Polynomial.coe_mapRingHom, map_sum, map_sum, Polynomial.eval_finsetSum]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, derivative_monomial, Polynomial.eval_monomial]
  rfl

theorem isUnit_of_residue_separable (hsh : IsSemistableShape w C x W θ) {f : Ω} (hfK : f ∈ grothendieckGroup C x W θ) (hf1 : w f = 1) :
    ∃ G : (MvPolynomial (Fin s) (valuationRing C w))[X],
      w ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
      w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1 := by
  classical
  have hW : ∀ l, w (W l) ≤ 1 := fun l => (valuation_lift_eq_one hsh l).le
  set gb : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ := ⟨TameExtensionCompatibility.ResidueReduction.residueMap w f, TameExtensionCompatibility.ResidueReduction.residue_mem_baseResidueField hsh f hfK hf1.le⟩ with hgb
  have hsep : (minpoly (TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) gb).Separable := TameExtensionCompatibility.ResidueReduction.isSeparable_residueField hsh gb
  set μ := minpoly (TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) gb with hμ
  have hroot : Polynomial.aeval gb μ = 0 := minpoly.aeval _ _
  have hder : Polynomial.aeval gb (derivative μ) ≠ 0 := hsep.aeval_derivative_ne_zero hroot
  set N := μ.natDegree + 1 with hN
  let cf : ℕ → TameExtensionCompatibility.ResidueReduction.residueField w := fun n => (((μ.coeff n : TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ) : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) : TameExtensionCompatibility.ResidueReduction.residueField w)
  obtain ⟨D, hD0, hA⟩ := exists_denominator cf (fun n => fractionField_adjoin_eq (μ.coeff n)) (Finset.range N)
  choose! A hA' using hA
  choose q hq1 hqr using fun n => exists_lift (C := C) hW (A n)
  have hsum : ((Polynomial.aeval gb μ : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) : TameExtensionCompatibility.ResidueReduction.residueField w) =
      ∑ n ∈ Finset.range N, cf n * TameExtensionCompatibility.ResidueReduction.residueMap w f ^ n := by
    rw [Polynomial.aeval_eq_sum_range]
    change (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ).val _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    rfl
  have hdsum : ((Polynomial.aeval gb (derivative μ) : TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ) : TameExtensionCompatibility.ResidueReduction.residueField w) =
      ∑ n ∈ Finset.range N, cf n * (n : TameExtensionCompatibility.ResidueReduction.residueField w) * TameExtensionCompatibility.ResidueReduction.residueMap w f ^ (n - 1) := by
    have hμs : derivative μ = ∑ n ∈ Finset.range N, Polynomial.monomial (n - 1) (μ.coeff n * (n : TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ)) := by
      conv_lhs => rw [as_sum_range' μ N (Nat.lt_succ_self _)]
      rw [map_sum]
      simp only [derivative_monomial]
    rw [hμs, map_sum]
    change (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ).val _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [aeval_monomial, map_mul, map_pow, map_natCast]
    rfl
  refine ⟨∑ n ∈ Finset.range N, Polynomial.monomial n (q n), ?_, ?_⟩
  · rw [eval_definingPolynomial]
    have hterm : ∀ n ∈ Finset.range N, w (MvPolynomial.aeval W (q n) * f ^ n) ≤ 1 := fun n _ =>
      TameExtensionCompatibility.ResidueReduction.le_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_pow hf1.le n)
    refine (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff (TameExtensionCompatibility.ResidueReduction.le_sum _ _ hterm)).1 ?_
    rw [TameExtensionCompatibility.ResidueReduction.residue_sum _ _ hterm]
    have ht : ∀ n ∈ Finset.range N, TameExtensionCompatibility.ResidueReduction.residueMap w (MvPolynomial.aeval W (q n) * f ^ n) =
        MvPolynomial.aeval (BaseValuationRing w W) D * (cf n * TameExtensionCompatibility.ResidueReduction.residueMap w f ^ n) := fun n hn => by
      rw [TameExtensionCompatibility.ResidueReduction.residue_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_pow hf1.le n), TameExtensionCompatibility.ResidueReduction.residue_pow hf1.le, hqr n, hA' n hn, mul_assoc]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← hsum, hroot]
    simp
  · rw [eval_derivative_definingPolynomial]
    have hterm : ∀ n ∈ Finset.range N, w (MvPolynomial.aeval W (q n) * (n : Ω) * f ^ (n - 1)) ≤ 1 :=
      fun n _ => TameExtensionCompatibility.ResidueReduction.le_mul (TameExtensionCompatibility.ResidueReduction.le_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_natCast (w := w) n)) (TameExtensionCompatibility.ResidueReduction.le_pow hf1.le _)
    refine TameExtensionCompatibility.ResidueReduction.valuation_eq_one_of_residue_ne_zero (TameExtensionCompatibility.ResidueReduction.le_sum _ _ hterm) ?_
    rw [TameExtensionCompatibility.ResidueReduction.residue_sum _ _ hterm]
    have ht : ∀ n ∈ Finset.range N, TameExtensionCompatibility.ResidueReduction.residueMap w (MvPolynomial.aeval W (q n) * (n : Ω) * f ^ (n - 1)) =
        MvPolynomial.aeval (BaseValuationRing w W) D * (cf n * (n : TameExtensionCompatibility.ResidueReduction.residueField w) * TameExtensionCompatibility.ResidueReduction.residueMap w f ^ (n - 1)) := fun n hn => by
      rw [TameExtensionCompatibility.ResidueReduction.residue_mul (TameExtensionCompatibility.ResidueReduction.le_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_natCast (w := w) n)) (TameExtensionCompatibility.ResidueReduction.le_pow hf1.le _),
        TameExtensionCompatibility.ResidueReduction.residue_mul (hq1 n) (TameExtensionCompatibility.ResidueReduction.le_natCast (w := w) n), TameExtensionCompatibility.ResidueReduction.residue_pow hf1.le, TameExtensionCompatibility.ResidueReduction.residue_natCast (w := w),
        hqr n, hA' n hn]
      ring
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← hdsum]
    exact mul_ne_zero hD0 fun h => hder (Subtype.ext h)

end

theorem exists_separable_residue (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : LocalUniformizationOfSeparableResidueField p w C := by
  intro _ _ r s x W θ hsh _ π x' hadm f hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  have hf1 : w (g / h) ≤ 1 := by rw [map_div₀, hh1, div_one]; exact valuation_le_one_of_mem_chartRing hsh hadm hg
  have hfK : g / h ∈ grothendieckGroup C x W θ := div_mem (chartRing_le_baseSubfield hadm hg) (chartRing_le_baseSubfield hadm hh)
  by_cases hlt : w (g / h) < 1
  · refine ⟨Polynomial.X, ?_, ?_⟩
    · rw [Polynomial.map_X, Polynomial.eval_X]; exact hlt
    · rw [Polynomial.map_X, Polynomial.derivative_X, Polynomial.eval_one, map_one]
  · exact isUnit_of_residue_separable hsh hfK (le_antisymm hf1 (not_lt.1 hlt))

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
