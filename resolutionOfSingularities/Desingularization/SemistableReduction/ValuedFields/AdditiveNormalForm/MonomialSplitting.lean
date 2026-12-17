import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WeightedValuation
open Finset Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm

lemma UltrametricNorm.mono {p : ℕ} {E : Type u} [Field E] {N : E → ℝ} (h : UltrametricNorm N) {σ : Type}
    [Fintype σ] (w : σ → E) (hw : ∀ s, N (w s) ≤ 1) (Q : σ → Fin p) : N (monomial w Q) ≤ 1 := by
  unfold monomial
  refine Finset.prod_induction _ (fun x => N x ≤ 1) (fun a b ha hb => ?_) (by simp [h.one])
    (fun s _ => ?_)
  · rw [h.mul]; exact mul_le_one₀ ha (h.nonneg b) hb
  · rw [h.pow_le]; exact pow_le_one₀ (h.nonneg _) (hw s)

lemma sum_split {R : Type u} [AddCommMonoid R] {p j e : ℕ} (F : (Fin j ⊕ Fin e → Fin p) → R) :
    ∑ Q, F Q = ∑ K, ∑ J, F (Sum.elim K J) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin j) (Fin e) (Fin p)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

lemma monomial_split {p j e : ℕ} {κ E : Type u} [Field κ] [Field E] (φ : κ →+* E) (u : Fin j → κ)
    (v : Fin e → E) (K : Fin j → Fin p) (J : Fin e → Fin p) :
    monomial (Sum.elim (fun s => φ (u s)) v) (Sum.elim K J) = φ (monomial u K) * monomial v J := by
  simp [monomial, Fintype.prod_sum_type, map_prod, map_pow]

section
variable {p : ℕ} {κ E : Type u} [Field κ] [Field E] (φ : κ →+* E) {j e : ℕ} {u : Fin j → κ}
  (hu : IsPullback p u) {ι β : Type} (d : ι → ℕ) (α : ι → β → κ)

def normCoordinate [NeZero p] (y : ι → E) (z : ι → (Fin j ⊕ Fin e → Fin p) → E) (J : Fin e → Fin p) :
    weightedValuation ι d j p → E :=
  Sum.elim (fun lI => z lI.1.1 (Sum.elim lI.2 J)) (fun l => if J = 0 then y l.1 else 0)

noncomputable def normVariable [Fintype ι] [NeZero p] (y : ι → E) (z : ι → (Fin j ⊕ Fin e → Fin p) → E)
    (K : Fin j → Fin p) (J : Fin e → Fin p) (b : β) : E :=
  ∑ q, φ (normExponent d hu α q (K, b)) * normCoordinate d y z J q ^ p ^ normDegree d q

lemma identity [Fact p.Prime] [CharP E p] [Fintype ι] [NeZero p] (v : Fin e → E) (y : ι → E)
    (z : ι → (Fin j ⊕ Fin e → Fin p) → E)
    (hz : ∀ l, y l = ∑ Q, monomial (Sum.elim (fun s => φ (u s)) v) Q * z l Q ^ p) (b : β) :
    ∑ l, φ (α l b) * y l ^ p ^ d l = ∑ Q, monomial (Sum.elim (fun s => φ (u s)) v) Q *
      normVariable φ hu d α y z (Q ∘ Sum.inl) (Q ∘ Sum.inr) b ^ p := by
  classical
  have hp : p ≠ 0 := NeZero.ne p
  rw [sum_split]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, monomial_split, normVariable]
  let Y : (Fin e → Fin p) → weightedValuation ι d j p → E := fun J q => (normCoordinate d y z J q ^ p ^ normDegree d q) ^ p
  have e1 : ∀ K J, φ (monomial u K) * monomial v J *
      (∑ q, φ (normExponent d hu α q (K, b)) * normCoordinate d y z J q ^ p ^ normDegree d q) ^ p =
      ∑ q, monomial v J * Y J q * φ (monomial u K * normExponent d hu α q (K, b) ^ p) := by
    intro K J
    rw [sum_pow_char, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [Y, map_mul, map_pow, mul_pow]; ring
  simp_rw [e1]
  rw [show (∑ K, ∑ J, ∑ q, monomial v J * Y J q * φ (monomial u K * normExponent d hu α q (K, b) ^ p)) =
      ∑ q, ∑ J, ∑ K, monomial v J * Y J q * φ (monomial u K * normExponent d hu α q (K, b) ^ p) from by
    calc _ = ∑ K, ∑ q, ∑ J, monomial v J * Y J q * φ (monomial u K * normExponent d hu α q (K, b) ^ p) :=
          sum_congr rfl fun K _ => sum_comm
      _ = ∑ q, ∑ K, ∑ J, monomial v J * Y J q * φ (monomial u K * normExponent d hu α q (K, b) ^ p) := sum_comm
      _ = _ := sum_congr rfl fun q _ => sum_comm]
  simp_rw [← mul_sum, ← map_sum, apply_gamma]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← Fintype.sum_subtype_add_sum_subtype (fun l => d l = 0) (fun l => φ (α l b) * y l ^ p ^ d l)]
  congr 1
  · refine sum_congr rfl fun l _ => ?_
    rw [l.2, pow_zero, pow_one, hz l, sum_split, mul_sum]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun J _ => ?_
    simp only [Y, normCoordinate, normDegree, Sum.elim_inl, pow_zero, pow_one, monomial_split, map_mul]; ring
  · refine sum_congr rfl fun l _ => ?_
    rw [sum_eq_single (0 : Fin e → Fin p)]
    · have hd : p ^ (d l.1 - 1) * p = p ^ d l.1 := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr l.2)]
      simp only [Y, normCoordinate, normDegree, Sum.elim_inr, if_pos rfl, ← pow_mul, hd]
      simp [monomial]; ring
    · intro J _ hJ
      simp only [Y, normCoordinate, normDegree, Sum.elim_inr, if_neg hJ]
      rw [zero_pow (pow_ne_zero _ hp), zero_pow hp]; ring
    · simp
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm
