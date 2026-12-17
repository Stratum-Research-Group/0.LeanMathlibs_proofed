import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.RestrictedSeriesExpansion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsIntegralPolyOver (E : Subfield P) {σ : Type} (q : MvPolynomial σ P) : Prop :=
  ∀ α, q.coeff α ∈ E ∧ ‖q.coeff α‖ ≤ 1

section
variable (E : Subfield P) {σ : Type}

lemma isIntegralPolyOver_zero : IsIntegralPolyOver E (0 : MvPolynomial σ P) := fun α => by simp [E.zero_mem]

lemma isIntegralPolyOver_add {p q : MvPolynomial σ P} (hp : IsIntegralPolyOver E p) (hq : IsIntegralPolyOver E q) : IsIntegralPolyOver E (p + q) :=
  fun α => by
    rw [MvPolynomial.coeff_add_apply]
    exact ⟨E.add_mem (hp α).1 (hq α).1,
      (Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_add_le_max _ _).trans (max_le (hp α).2 (hq α).2)⟩

lemma isIntegralPolyOver_C {c : P} (hc : c ∈ E) (hc1 : ‖c‖ ≤ 1) :
    IsIntegralPolyOver E (MvPolynomial.C c : MvPolynomial σ P) :=
  fun α => by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact ⟨hc, hc1⟩
    · simp [E.zero_mem]

lemma isIntegralPolyOver_one : IsIntegralPolyOver E (1 : MvPolynomial σ P) := by
  simpa using isIntegralPolyOver_C E (σ := σ) E.one_mem (by simp)

lemma isIntegralPolyOver_X (ν : σ) : IsIntegralPolyOver E (MvPolynomial.X ν : MvPolynomial σ P) := fun α => by
  classical
  rw [MvPolynomial.coeff_X']
  split_ifs
  · exact ⟨E.one_mem, by simp⟩
  · simp [E.zero_mem]

lemma isIntegralPolyOver_mul {p q : MvPolynomial σ P} (hp : IsIntegralPolyOver E p) (hq : IsIntegralPolyOver E q) : IsIntegralPolyOver E (p * q) :=
  fun α => by
    classical
    rw [MvPolynomial.coeff_mul]
    refine ⟨E.sum_mem fun x _ => E.mul_mem (hp _).1 (hq _).1,
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_⟩
    rw [norm_mul]
    exact mul_le_one₀ (hp _).2 (norm_nonneg _) (hq _).2

end

section
variable (E : Subfield P) {M : ℕ} (D : ℕ) {r : ℕ} (x : Fin M → P) (a₀ : Fin r → P)

noncomputable def boundedMonomial (J : Fin M → Fin D) : P := ∏ b, x b ^ (J b : ℕ)

def IsPolynomialCombination (y : P) : Prop := ∃ q : (Fin M → Fin D) → MvPolynomial (Fin r) P, (∀ J, IsIntegralPolyOver E (q J)) ∧
  y = ∑ J, MvPolynomial.eval a₀ (q J) * boundedMonomial D x J

variable {D x a₀ E}

lemma isPolynomialCombination_zero : IsPolynomialCombination E D x a₀ 0 := ⟨fun _ => 0, fun _ => isIntegralPolyOver_zero E, by simp⟩

lemma isPolynomialCombination_add {y y' : P} (h : IsPolynomialCombination E D x a₀ y) (h' : IsPolynomialCombination E D x a₀ y') : IsPolynomialCombination E D x a₀ (y + y') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  refine ⟨fun J => q J + q' J, fun J => isIntegralPolyOver_add E (hq J) (hq' J), ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]

lemma isPolynomialCombination_sum {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, IsPolynomialCombination E D x a₀ (f i)) :
    IsPolynomialCombination E D x a₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolynomialCombination_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isPolynomialCombination_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma isPolynomialCombination_eval_mul {R : MvPolynomial (Fin r) P} (hR : IsIntegralPolyOver E R) {y : P} (h : IsPolynomialCombination E D x a₀ y) :
    IsPolynomialCombination E D x a₀ (MvPolynomial.eval a₀ R * y) := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨fun J => R * q J, fun J => isIntegralPolyOver_mul E hR (hq J), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul]; ring

lemma isPolynomialCombination_boundedMonomial (J : Fin M → Fin D) : IsPolynomialCombination E D x a₀ (boundedMonomial D x J) := by
  classical
  refine ⟨fun J' => if J' = J then 1 else 0, fun J' => ?_, ?_⟩
  · show IsIntegralPolyOver E (if J' = J then 1 else 0)
    split_ifs
    · exact isIntegralPolyOver_one E
    · exact isIntegralPolyOver_zero E
  · simp only [apply_ite (MvPolynomial.eval a₀), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma boundedMonomial_update (J : Fin M → Fin D) (a : Fin M) (v : Fin D) :
    boundedMonomial D x (Function.update J a v) = x a ^ (v : ℕ) * ∏ b ∈ Finset.univ.erase a, x b ^ (J b : ℕ) := by
  classical
  rw [boundedMonomial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma boundedMonomial_eq_mul_prod_erase (J : Fin M → Fin D) (a : Fin M) :
    boundedMonomial D x J = x a ^ (J a : ℕ) * ∏ b ∈ Finset.univ.erase a, x b ^ (J b : ℕ) := by
  classical
  rw [← boundedMonomial_update, Function.update_eq_self]

variable (idx : Fin M → Fin D → Fin r)
  (hx : ∀ a, x a ^ D = ∑ i, a₀ (idx a i) * x a ^ (i : ℕ))
include hx

lemma isPolynomialCombination_mul_boundedMonomial (a : Fin M) (J : Fin M → Fin D) : IsPolynomialCombination E D x a₀ (x a * boundedMonomial D x J) := by
  classical
  by_cases h : (J a : ℕ) + 1 < D
  · have : x a * boundedMonomial D x J = boundedMonomial D x (Function.update J a ⟨J a + 1, h⟩) := by
      rw [boundedMonomial_update, boundedMonomial_eq_mul_prod_erase J a]; simp only; ring
    rw [this]; exact isPolynomialCombination_boundedMonomial _
  · have hD : (J a : ℕ) + 1 = D := le_antisymm (J a).2 (not_lt.1 h)
    have : x a * boundedMonomial D x J = ∑ i : Fin D, MvPolynomial.eval a₀ (MvPolynomial.X (idx a i)) *
        boundedMonomial D x (Function.update J a i) := by
      simp only [boundedMonomial_update, MvPolynomial.eval_X]
      rw [boundedMonomial_eq_mul_prod_erase J a, ← mul_assoc, ← pow_succ', hD, hx a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact isPolynomialCombination_sum _ _ fun i _ => isPolynomialCombination_eval_mul (isIntegralPolyOver_X E _) (isPolynomialCombination_boundedMonomial _)

lemma isPolynomialCombination_mul (a : Fin M) {y : P} (h : IsPolynomialCombination E D x a₀ y) : IsPolynomialCombination E D x a₀ (x a * y) := by
  obtain ⟨q, hq, rfl⟩ := h
  rw [Finset.mul_sum]
  refine isPolynomialCombination_sum _ _ fun J _ => ?_
  rw [show x a * (MvPolynomial.eval a₀ (q J) * boundedMonomial D x J) =
    MvPolynomial.eval a₀ (q J) * (x a * boundedMonomial D x J) by ring]
  exact isPolynomialCombination_eval_mul (hq J) (isPolynomialCombination_mul_boundedMonomial idx hx a J)

lemma isPolynomialCombination_mono [NeZero D] (I : Fin M →₀ ℕ) : IsPolynomialCombination E D x a₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x 0 = boundedMonomial D x 0 := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, boundedMonomial]
    rw [this]; exact isPolynomialCombination_boundedMonomial _
  | single_add a b f _ _ ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]
    clear * - ih hx
    induction b with
    | zero => simpa using ih
    | succ n ihn => rw [pow_succ', mul_assoc]; exact isPolynomialCombination_mul idx hx a ihn

end

end Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation
