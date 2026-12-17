import Desingularization.SemistableReduction.LevelSubgroups.AffinoidCurveData
import Desingularization.CompleteValuedFields.EvalTsum
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_add_le_max (x y : P) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact norm_add_le_max x (-y)

lemma norm_sum_lt_of_forall_lt {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → P) {c : ℝ} (h : ∀ i, ‖t i‖ < c) :
    ‖∑ i, t i‖ < c := by
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset ι) t
  exact hi.trans_lt (h i)

lemma norm_basisMonomial_le_one {s N : ℕ} (z : Fin s → P) (hz : ∀ i, ‖z i‖ ≤ 1) (I : Fin s → Fin N) :
    ‖basisMonomial z I‖ ≤ 1 := by
  rw [basisMonomial, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i))

def away (C : Subring P) (f : C) (hf : (f : P) ≠ 0) : Subring P where
  carrier := {y | ∃ (x : C) (e : ℕ), y = x / (f : P) ^ e}
  mul_mem' := by
    rintro _ _ ⟨x, e, rfl⟩ ⟨x', e', rfl⟩
    refine ⟨x * x', e + e', ?_⟩
    push_cast; rw [pow_add]; field_simp
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, e, rfl⟩ ⟨x', e', rfl⟩
    refine ⟨x * f ^ e' + x' * f ^ e, e + e', ?_⟩
    push_cast; rw [pow_add]; field_simp; try ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, e, rfl⟩
    exact ⟨-x, e, by push_cast; ring⟩

def closureAway (C : Subring P) (f : C) (hf : (f : P) ≠ 0) : Subring P := (away C f hf).topologicalClosure

lemma coe_closureAway (C : Subring P) (f : C) (hf : (f : P) ≠ 0) :
    (closureAway C f hf : Set P) = closure {y | ∃ (x : C) (e : ℕ), y = x / (f : P) ^ e} := rfl

lemma mem_closureAway_of_mem (C : Subring P) (f : C) (hf : (f : P) ≠ 0) {x : P} (hx : x ∈ C) : x ∈ closureAway C f hf :=
  subset_closure ⟨⟨x, hx⟩, 0, by simp⟩

lemma inv_pow_mem_closureAway (C : Subring P) (f : C) (hf : (f : P) ≠ 0) (e : ℕ) :
    ((f : P) ^ e)⁻¹ ∈ closureAway C f hf :=
  subset_closure ⟨1, e, by simp⟩

lemma isClosed_closureAway (C : Subring P) (f : C) (hf : (f : P) ≠ 0) : IsClosed (closureAway C f hf : Set P) :=
  isClosed_closure
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma one_le_norm_sum_basisMonomial_mul_pow (C : Subring P) (f : C) (hf1 : ‖(f : P)‖ = 1) {s : ℕ} (z : Fin s → P)
    (hz : ∀ i, ‖z i‖ ≤ 1)
    (hInd : ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ C ∧ ‖c I‖ ≤ 1) →
      ‖∑ I, basisMonomial z I * c I ^ p‖ < 1 → ∀ I, ‖c I‖ < 1)
    (hf : (f : P) ≠ 0) (c : (Fin s → Fin p) → P) (hc : ∀ I, c I ∈ closureAway C f hf)
    (hc1 : ∀ I, ‖c I‖ ≤ 1) (I0 : Fin s → Fin p) (hI0 : ‖c I0‖ = 1) :
    1 ≤ ‖∑ I, basisMonomial z I * c I ^ p‖ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hcl : ∀ I, ∃ (x : C) (e : ℕ), ‖c I - x / (f : P) ^ e‖ < 1 := by
    intro I
    have h := hc I
    rw [← SetLike.mem_coe, coe_closureAway, Metric.mem_closure_iff] at h
    obtain ⟨b, ⟨x, e, rfl⟩, hb⟩ := h 1 one_pos
    exact ⟨x, e, by rwa [dist_eq_norm] at hb⟩
  choose x e hxe using hcl
  set E := ∑ I, e I with hE
  have heE : ∀ I, e I ≤ E := fun I =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ I)
  set w : (Fin s → Fin p) → P := fun I => (x I : P) / (f : P) ^ e I with hw
  set x' : (Fin s → Fin p) → P := fun I => (x I : P) * (f : P) ^ (E - e I) with hx'
  have hwx : ∀ I, w I = x' I / (f : P) ^ E := by
    intro I
    simp only [hw, hx']
    rw [← Nat.add_sub_cancel' (heE I), pow_add, Nat.add_sub_cancel_left]
    field_simp
  have hw1 : ∀ I, ‖w I‖ ≤ 1 := by
    intro I
    have : w I = c I - (c I - w I) := by ring
    rw [this]
    exact (norm_sub_le_max _ _).trans (max_le (hc1 I) (hxe I).le)
  have hfE : ∀ n : ℕ, ‖(f : P) ^ n‖ = 1 := fun n => by rw [norm_pow, hf1, one_pow]
  have hx'n : ∀ I, ‖x' I‖ = ‖w I‖ := by
    intro I
    rw [hwx I, norm_div, hfE, div_one]
  have hw0 : ¬ ‖w I0‖ < 1 := by
    intro h
    have h2 := norm_add_le_max (w I0) (c I0 - w I0)
    rw [add_sub_cancel] at h2
    have := lt_of_le_of_lt h2 (max_lt h (hxe I0))
    rw [hI0] at this
    exact lt_irrefl _ this
  have hS : 1 ≤ ‖∑ I, basisMonomial z I * x' I ^ p‖ := by
    by_contra h
    have := hInd x' (fun I => ⟨C.mul_mem (x I).2 (C.pow_mem f.2 _), (hx'n I).le.trans (hw1 I)⟩)
      (lt_of_not_ge h) I0
    rw [hx'n] at this
    exact hw0 this
  have hSw : ∑ I, basisMonomial z I * w I ^ p = (∑ I, basisMonomial z I * x' I ^ p) / ((f : P) ^ E) ^ p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hwx I, div_pow, mul_div_assoc]
  have hSw1 : 1 ≤ ‖∑ I, basisMonomial z I * w I ^ p‖ := by
    rw [hSw, norm_div, norm_pow, hfE, one_pow, div_one]
    exact hS
  by_contra hlt
  push Not at hlt
  have hd : ∑ I, basisMonomial z I * w I ^ p =
      ∑ I, basisMonomial z I * c I ^ p - ∑ I, basisMonomial z I * (c I - w I) ^ p := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [sub_pow_char]
    ring
  have hsmall : ‖∑ I, basisMonomial z I * (c I - w I) ^ p‖ < 1 := by
    apply norm_sum_lt_of_forall_lt
    intro I
    rw [norm_mul, norm_pow]
    calc ‖basisMonomial z I‖ * ‖c I - w I‖ ^ p ≤ 1 * ‖c I - w I‖ ^ p :=
          mul_le_mul_of_nonneg_right (norm_basisMonomial_le_one z hz I) (by positivity)
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (norm_nonneg _) (hxe I) hp.ne'
  have := (norm_sub_le_max _ _).trans_lt (max_lt hlt hsmall)
  rw [← hd] at this
  exact absurd hSw1 (not_le.mpr this)

lemma pow_norm_le_norm_sum_basisMonomial_mul_pow (C : Subring P) (f : C) (hf1 : ‖(f : P)‖ = 1) {s : ℕ} (z : Fin s → P)
    (hz : ∀ i, ‖z i‖ ≤ 1)
    (hInd : ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ C ∧ ‖c I‖ ≤ 1) →
      ‖∑ I, basisMonomial z I * c I ^ p‖ < 1 → ∀ I, ‖c I‖ < 1)
    (hf : (f : P) ≠ 0) (hsc : ∀ r : ℝ, 0 < r → ∃ l ∈ C, ‖l‖ = r)
    (c : (Fin s → Fin p) → P) (hc : ∀ I, c I ∈ closureAway C f hf) (J : Fin s → Fin p) :
    ‖c J‖ ^ p ≤ ‖∑ I, basisMonomial z I * c I ^ p‖ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨I0, hI0⟩ := Finite.exists_max (fun I => ‖c I‖)
  set M := ‖c I0‖ with hMdef
  rcases (norm_nonneg (c I0)).eq_or_lt with h0 | hM
  · have : ‖c J‖ = 0 := le_antisymm (h0 ▸ hI0 J) (norm_nonneg _)
    rw [this, zero_pow hp.ne']
    exact norm_nonneg _
  obtain ⟨l, hlC, hl⟩ := hsc M⁻¹ (inv_pos.mpr hM)
  have hlA := mem_closureAway_of_mem C f hf hlC
  have key := one_le_norm_sum_basisMonomial_mul_pow C f hf1 z hz hInd hf (fun I => l * c I)
    (fun I => (closureAway C f hf).mul_mem hlA (hc I))
    (fun I => by
      rw [norm_mul, hl]
      calc M⁻¹ * ‖c I‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hI0 I) (inv_nonneg.mpr hM.le)
        _ = 1 := inv_mul_cancel₀ hM.ne') I0
    (by rw [norm_mul, hl]; exact inv_mul_cancel₀ hM.ne')
  have heq : ∑ I, basisMonomial z I * (l * c I) ^ p = l ^ p * ∑ I, basisMonomial z I * c I ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [heq, norm_mul, norm_pow, hl, inv_pow] at key
  have hMp : 0 < M ^ p := pow_pos hM p
  calc ‖c J‖ ^ p ≤ M ^ p := pow_le_pow_left₀ (norm_nonneg _) (hI0 J) p
    _ = M ^ p * 1 := (mul_one _).symm
    _ ≤ M ^ p * ((M ^ p)⁻¹ * ‖∑ I, basisMonomial z I * c I ^ p‖) := mul_le_mul_of_nonneg_left key hMp.le
    _ = ‖∑ I, basisMonomial z I * c I ^ p‖ := mul_inv_cancel_left₀ hMp.ne' _
end

end Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
