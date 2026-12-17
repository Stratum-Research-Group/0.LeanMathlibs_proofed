import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.StatementDefinitionsSupplement
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace DualDerivations
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_aeval_le_one_and_sub_lt_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {ι : Type} {s : ℕ}
    {z : ι → Ω} {W : Fin s → Ω} (hz : ∀ i, w (z i) < 1) (hW : Desingularization.AlgebraicIndependentResidues k w W)
    (P : MvPolynomial (ι ⊕ Fin s) k) :
    w (MvPolynomial.aeval (Sum.elim z W) P) ≤ 1 ∧
      w (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W) P) ≤ 1 ∧
      w (MvPolynomial.aeval (Sum.elim z W) P - MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W) P) < 1 := by
  have hW1 : ∀ j, w (W j) ≤ 1 := fun j => by
    have h := hW (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
    rw [MvPolynomial.aeval_X] at h
    exact h.le
  have hC : ∀ c : k, w (algebraMap k Ω c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hw c hc).le
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, sub_self, map_zero]
    exact ⟨hC c, hC c, zero_lt_one⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨w.map_add_le hp.1 hq.1, w.map_add_le hp.2.1 hq.2.1, ?_⟩
    rw [add_sub_add_comm]
    exact w.map_add_lt hp.2.2 hq.2.2
  | mul_X p n hp =>
    have hx : w (Sum.elim z W n) ≤ 1 ∧ w (Sum.elim (fun _ => (0 : Ω)) W n) ≤ 1 ∧
        w (Sum.elim z W n - Sum.elim (fun _ => (0 : Ω)) W n) < 1 := by
      rcases n with i | j
      · simp only [Sum.elim_inl, map_zero, sub_zero]
        exact ⟨(hz i).le, zero_le_one, hz i⟩
      · simp only [Sum.elim_inr, sub_self, map_zero]
        exact ⟨hW1 j, hW1 j, zero_lt_one⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨mul_le_one' hp.1 hx.1, mul_le_one' hp.2.1 hx.2.1, ?_⟩
    have e : MvPolynomial.aeval (Sum.elim z W) p * Sum.elim z W n -
        MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W) p * Sum.elim (fun _ => (0 : Ω)) W n =
        (MvPolynomial.aeval (Sum.elim z W) p - MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W) p) *
          Sum.elim z W n +
        MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W) p *
          (Sum.elim z W n - Sum.elim (fun _ => (0 : Ω)) W n) := by ring
    rw [e]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hx.1) hp.2.2
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hp.2.1) hx.2.2

theorem valuation_eval_sub_lt_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {ι : Type} {s : ℕ}
    {z : ι → Ω} {W : Fin s → Ω} (hz : ∀ i, w (z i) < 1) (hW : Desingularization.AlgebraicIndependentResidues k w W)
    (Q : (MvPolynomial (ι ⊕ Fin s) k)[X]) {a : Ω} (ha : w a ≤ 1) :
    w ((Q.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom).eval a -
      (Q.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom).eval a) < 1 := by
  have key : ∀ p : MvPolynomial (ι ⊕ Fin s) k,
      w (MvPolynomial.aeval (Sum.elim z W) p - MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W) p) < 1 :=
    fun p => (valuation_aeval_le_one_and_sub_lt_one hw hz hW p).2.2
  refine Polynomial.induction_on Q (fun p => ?_) (fun p q hp hq => ?_) (fun n p hp => ?_)
  · simp only [Polynomial.map_C, Polynomial.eval_C]
    exact key p
  · simp only [Polynomial.map_add, Polynomial.eval_add]
    rw [add_sub_add_comm]
    exact w.map_add_lt hp hq
  · have e : ∀ f : MvPolynomial (ι ⊕ Fin s) k →+* Ω,
        ((Polynomial.C p * Polynomial.X ^ (n + 1)).map f).eval a =
          ((Polynomial.C p * Polynomial.X ^ n).map f).eval a * a := by
      intro f
      simp [pow_succ, mul_assoc]
    rw [e, e, ← sub_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ha) hp

end DualDerivations
open DualDerivations

private def unitBallSubalgebra {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) : Subalgebra k Ω where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    show w (a * b) ≤ 1
    rw [map_mul]
    exact mul_le_one' ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := w.map_add_le ha hb
  zero_mem' := by simp
  algebraMap_mem' c := by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hw c hc).le

private theorem valuation_le_one_of_mem_algebra_adjoin {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {T : Set Ω}
    (hT : ∀ x ∈ T, w x ≤ 1) : ∀ y ∈ Algebra.adjoin k T, w y ≤ 1 := fun y hy =>
  (Algebra.adjoin_le (S := unitBallSubalgebra w hw) (fun x hx => hT x hx)) hy

theorem henselizationEqOfStandardPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hB : Desingularization.SemistableReduction.ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) : Desingularization.SemistableReduction.Charts.HenselizationEqOfStandardPresentation k Ω w := by
  intro K ι _ z s W θ G hz hW hG hθ hθ' hK
  
  have hcoef : ∀ c, w (MvPolynomial.aeval (Sum.elim z W) c) ≤ 1 ∧
      w (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W) c) ≤ 1 ∧
      w (MvPolynomial.aeval (Sum.elim z W) c - MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W) c) < 1 :=
    fun c => DualDerivations.valuation_aeval_le_one_and_sub_lt_one hw hz hW c
  have hW1 : ∀ j, w (W j) ≤ 1 := fun j => by
    have h := hW (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
    rw [MvPolynomial.aeval_X] at h
    exact h.le
  have hGzm : (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom).Monic := hG.map _
  have hG0m : (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom).Monic := hG.map _
  have hθ1 : w θ ≤ 1 :=
    valuation_le_one_of_monic_of_eval_eq_zero hGzm
      (fun i => by rw [Polynomial.coeff_map]; exact (hcoef _).1) hθ
  
  have hG0θ : w ((G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom).eval θ) < 1 := by
    have h := DualDerivations.valuation_eval_sub_lt_one hw hz hW G hθ1
    rw [hθ, zero_sub, Valuation.map_neg] at h
    exact h
  have hder : ∀ x : Ω, w x ≤ 1 →
      w ((Polynomial.derivative (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom)).eval x -
        (Polynomial.derivative
          (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).eval x) < 1 := by
    intro x hx
    rw [Polynomial.derivative_map, Polynomial.derivative_map]
    exact DualDerivations.valuation_eval_sub_lt_one hw hz hW (Polynomial.derivative G) hx
  have hG0'θ : w ((Polynomial.derivative
      (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).eval θ) = 1 := by
    have e : (Polynomial.derivative
        (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).eval θ =
        (Polynomial.derivative (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom)).eval θ +
          -((Polynomial.derivative (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom)).eval θ -
            (Polynomial.derivative
              (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).eval θ) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left, hθ']
    rw [Valuation.map_neg, hθ']
    exact hder θ hθ1
  
  obtain ⟨θ₀, hroot, hθθ₀⟩ : ∃ θ₀,
      (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom).eval θ₀ = 0 ∧
        w (θ - θ₀) < 1 := by
    by_contra hne
    simp only [not_exists, not_and, not_lt] at hne
    have hsp := IsAlgClosed.splits (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)
    have h1 : (1 : ℝ≥0) ≤
        w ((G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom).eval θ) := by
      rw [hsp.eval_eq_prod_roots_of_monic hG0m, map_multiset_prod, Multiset.map_map]
      apply Multiset.one_le_prod_of_one_le
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact hne r ((Polynomial.mem_roots hG0m.ne_zero).1 hr)
    exact absurd hG0θ (not_lt.2 h1)
  have hθ₀1 : w θ₀ ≤ 1 := by
    have e : θ₀ = θ - (θ - θ₀) := by ring
    rw [e]
    exact w.map_sub_le hθ1 hθθ₀.le
  have hG0'θ₀ : w ((Polynomial.derivative
      (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).eval θ₀) = 1 := by
    have hc : ∀ i, w ((Polynomial.derivative
        (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).coeff i) ≤ 1 := by
      intro i
      rw [Polynomial.derivative_map, Polynomial.coeff_map]
      exact (hcoef _).2.1
    have h := valuation_eval_sub_le hc hθ₀1 hθ1
    have e : (Polynomial.derivative
        (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).eval θ₀ =
        (Polynomial.derivative
          (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).eval θ +
        ((Polynomial.derivative
          (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).eval θ₀ -
        (Polynomial.derivative
          (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom)).eval θ) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left, hG0'θ]
    rw [hG0'θ]
    refine lt_of_le_of_lt h ?_
    rw [← Valuation.map_neg, neg_sub]
    exact hθθ₀
  
  have hmem : ∀ (x : ι ⊕ Fin s → Ω) (B : Subalgebra k Ω), (∀ j, x j ∈ B) →
      ∀ c : MvPolynomial (ι ⊕ Fin s) k, MvPolynomial.aeval x c ∈ B := by
    intro x B hx c
    have h1 : MvPolynomial.aeval x c ∈ Algebra.adjoin k (Set.range x) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨c, rfl⟩
    exact (Algebra.adjoin_le (S := B) (Set.range_subset_iff.2 hx)) h1
  have hrange : ∀ x ∈ Set.range (Sum.elim z W), w x ≤ 1 := by
    rintro _ ⟨j, rfl⟩
    rcases j with i | j
    · exact (hz i).le
    · exact hW1 j
  
  set K₀ : IntermediateField k Ω := IntermediateField.adjoin k (insert θ₀ (Set.range (Sum.elim z W))) with hK₀
  
  have hθ₀K : θ₀ ∈ Desingularization.henselization w K := by
    set A : Subalgebra k Ω := Algebra.adjoin k (insert θ (Set.range (Sum.elim z W))) with hA
    have hAball : ∀ f ∈ A, w f ≤ 1 :=
      valuation_le_one_of_mem_algebra_adjoin hw (fun x hx => by
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact hθ1
        · exact hrange x hx)
    have hAK : A ≤ K.toSubalgebra := by
      rw [hA]
      apply Algebra.adjoin_le
      rw [hK]
      exact IntermediateField.subset_adjoin k _
    have hH : IsHenselianRoot w A
        (G.map (MvPolynomial.aeval (Sum.elim (fun _ => (0 : Ω)) W)).toRingHom) θ θ₀ := by
      refine ⟨hG0m, fun i => ?_, Algebra.subset_adjoin (Set.mem_insert _ _), hroot, hG0'θ₀, ?_⟩
      · rw [Polynomial.coeff_map]
        refine hmem _ A (fun j => ?_) _
        rcases j with i | j
        · exact A.zero_mem
        · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨Sum.inr j, rfl⟩)
      · rw [← Valuation.map_neg, neg_sub]
        exact hθθ₀
    exact hH.mem_henselization hAball hAK
  
  have hθK₀ : θ ∈ Desingularization.henselization w K₀ := by
    set A : Subalgebra k Ω := Algebra.adjoin k (insert θ₀ (Set.range (Sum.elim z W))) with hA
    have hAball : ∀ f ∈ A, w f ≤ 1 :=
      valuation_le_one_of_mem_algebra_adjoin hw (fun x hx => by
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact hθ₀1
        · exact hrange x hx)
    have hAK : A ≤ K₀.toSubalgebra := by
      rw [hA]
      apply Algebra.adjoin_le
      exact IntermediateField.subset_adjoin k _
    have hH : IsHenselianRoot w A (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom) θ₀ θ := by
      refine ⟨hGzm, fun i => ?_, Algebra.subset_adjoin (Set.mem_insert _ _), hθ, hθ', hθθ₀⟩
      rw [Polynomial.coeff_map]
      exact hmem _ A (fun j => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)) _
    exact hH.mem_henselization hAball hAK
  
  have hcmp : ∀ (K₁ K₂ : IntermediateField k Ω) (t : Ω),
      K₁ = IntermediateField.adjoin k (insert t (Set.range (Sum.elim z W))) →
      Set.range (Sum.elim z W) ⊆ K₂ → t ∈ Desingularization.henselization w K₂ →
      Desingularization.henselization w K₁ ⊆ Desingularization.henselization w K₂ := by
    intro K₁ K₂ t hK₁ hr ht
    obtain ⟨⟨E, hE⟩, hsub, hmono, -⟩ := hB K₂
    apply hmono K₁
    have hle : K₁ ≤ E := by
      rw [hK₁, IntermediateField.adjoin_le_iff]
      intro x hx
      show x ∈ (E : Set Ω)
      rw [hE]
      rcases Set.mem_insert_iff.1 hx with rfl | hx
      · exact ht
      · exact hsub (hr hx)
    intro x hx
    have : x ∈ (E : Set Ω) := hle hx
    rwa [hE] at this
  refine ⟨θ₀, hroot, hθθ₀, ?_⟩
  apply Set.Subset.antisymm
  · refine hcmp K K₀ θ hK ?_ hθK₀
    intro x hx
    exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hx)
  · refine hcmp K₀ K θ₀ hK₀ ?_ hθ₀K
    intro x hx
    rw [hK]
    exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hx)

end Desingularization.SemistableReduction.Charts
