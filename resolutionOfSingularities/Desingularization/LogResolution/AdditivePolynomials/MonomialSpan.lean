import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesApprox
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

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
      (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans (max_le (hp α).2 (hq α).2)⟩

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

noncomputable def monomial (J : Fin M → Fin D) : P := ∏ b, x b ^ (J b : ℕ)

def IsMonomialSpan (y : P) : Prop := ∃ q : (Fin M → Fin D) → MvPolynomial (Fin r) P, (∀ J, IsIntegralPolyOver E (q J)) ∧
  y = ∑ J, MvPolynomial.eval a₀ (q J) * monomial D x J

variable {D x a₀ E}

lemma isMonomialSpan_zero : IsMonomialSpan E D x a₀ 0 := ⟨fun _ => 0, fun _ => isIntegralPolyOver_zero E, by simp⟩

lemma isMonomialSpan_add {y y' : P} (h : IsMonomialSpan E D x a₀ y) (h' : IsMonomialSpan E D x a₀ y') : IsMonomialSpan E D x a₀ (y + y') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  refine ⟨fun J => q J + q' J, fun J => isIntegralPolyOver_add E (hq J) (hq' J), ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]

lemma isMonomialSpan_sum {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, IsMonomialSpan E D x a₀ (f i)) :
    IsMonomialSpan E D x a₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomialSpan_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isMonomialSpan_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma isMonomialSpan_eval_mul {R : MvPolynomial (Fin r) P} (hR : IsIntegralPolyOver E R) {y : P} (h : IsMonomialSpan E D x a₀ y) :
    IsMonomialSpan E D x a₀ (MvPolynomial.eval a₀ R * y) := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨fun J => R * q J, fun J => isIntegralPolyOver_mul E hR (hq J), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul]; ring

lemma isMonomialSpan_monomial (J : Fin M → Fin D) : IsMonomialSpan E D x a₀ (monomial D x J) := by
  classical
  refine ⟨fun J' => if J' = J then 1 else 0, fun J' => ?_, ?_⟩
  · show IsIntegralPolyOver E (if J' = J then 1 else 0)
    split_ifs
    · exact isIntegralPolyOver_one E
    · exact isIntegralPolyOver_zero E
  · simp only [apply_ite (MvPolynomial.eval a₀), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma monomial_update (J : Fin M → Fin D) (a : Fin M) (v : Fin D) :
    monomial D x (Function.update J a v) = x a ^ (v : ℕ) * ∏ b ∈ Finset.univ.erase a, x b ^ (J b : ℕ) := by
  classical
  rw [monomial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma monomial_eq_mul_prod_erase (J : Fin M → Fin D) (a : Fin M) :
    monomial D x J = x a ^ (J a : ℕ) * ∏ b ∈ Finset.univ.erase a, x b ^ (J b : ℕ) := by
  classical
  rw [← monomial_update, Function.update_eq_self]

variable (idx : Fin M → Fin D → Fin r)
  (hx : ∀ a, x a ^ D = ∑ i, a₀ (idx a i) * x a ^ (i : ℕ))
include hx

lemma isMonomialSpan_coord_mul_monomial (a : Fin M) (J : Fin M → Fin D) : IsMonomialSpan E D x a₀ (x a * monomial D x J) := by
  classical
  by_cases h : (J a : ℕ) + 1 < D
  · have : x a * monomial D x J = monomial D x (Function.update J a ⟨J a + 1, h⟩) := by
      rw [monomial_update, monomial_eq_mul_prod_erase J a]; simp only; ring
    rw [this]; exact isMonomialSpan_monomial _
  · have hD : (J a : ℕ) + 1 = D := le_antisymm (J a).2 (not_lt.1 h)
    have : x a * monomial D x J = ∑ i : Fin D, MvPolynomial.eval a₀ (MvPolynomial.X (idx a i)) *
        monomial D x (Function.update J a i) := by
      simp only [monomial_update, MvPolynomial.eval_X]
      rw [monomial_eq_mul_prod_erase J a, ← mul_assoc, ← pow_succ', hD, hx a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact isMonomialSpan_sum _ _ fun i _ => isMonomialSpan_eval_mul (isIntegralPolyOver_X E _) (isMonomialSpan_monomial _)

lemma isMonomialSpan_coord_mul (a : Fin M) {y : P} (h : IsMonomialSpan E D x a₀ y) : IsMonomialSpan E D x a₀ (x a * y) := by
  obtain ⟨q, hq, rfl⟩ := h
  rw [Finset.mul_sum]
  refine isMonomialSpan_sum _ _ fun J _ => ?_
  rw [show x a * (MvPolynomial.eval a₀ (q J) * monomial D x J) =
    MvPolynomial.eval a₀ (q J) * (x a * monomial D x J) by ring]
  exact isMonomialSpan_eval_mul (hq J) (isMonomialSpan_coord_mul_monomial idx hx a J)

lemma isMonomialSpan_monomialEval [NeZero D] (I : Fin M →₀ ℕ) : IsMonomialSpan E D x a₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x 0 = monomial D x 0 := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, monomial]
    rw [this]; exact isMonomialSpan_monomial _
  | single_add a b f _ _ ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]
    clear * - ih hx
    induction b with
    | zero => simpa using ih
    | succ n ihn => rw [pow_succ', mul_assoc]; exact isMonomialSpan_coord_mul idx hx a ihn

end

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
