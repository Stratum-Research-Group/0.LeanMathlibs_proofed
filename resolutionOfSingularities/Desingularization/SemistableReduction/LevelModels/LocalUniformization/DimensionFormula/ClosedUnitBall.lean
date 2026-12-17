import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupPrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition

universe rbu
private theorem Desingularization.SemistableReduction.toFun_algebraMap_integer_le_one {k K : Type rbu} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (c : vk.integer) : w.v (algebraMap k K (c : k)) ≤ 1 := by
  rcases w.triv with h | h
  · rw [h]; exact_mod_cast (Valuation.mem_integer_iff _ _).mp c.2
  · by_cases h0 : (c : k) = 0
    · rw [h0, map_zero]
      have h1 := w.mul 0 w.R.zero_mem 0 w.R.zero_mem
      rw [mul_zero] at h1
      nlinarith [w.nonneg 0]
    · exact (h _ h0).le

noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 := (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

def closedUnitBall (w : SeminormPoint vk K) : Subalgebra vk.integer K where
  carrier := {x | x ∈ w.R ∧ w.v x ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [w.mul a ha.1 b hb.1]; nlinarith [w.nonneg a, w.nonneg b, ha.2, hb.2]⟩
  one_mem' := ⟨one_mem _, w.one.le⟩
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, (w.add a ha.1 b hb.1).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨zero_mem _, by rw [toFun_zero]; exact zero_le_one⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, (Desingularization.SemistableReduction.toFun_algebraMap_integer_le_one w c)⟩

theorem toFun_pow (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem toFun_neg (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have h1 : w.v (-1) = 1 := by
    have e := w.mul (-1) (neg_mem (one_mem _)) (-1) (neg_mem (one_mem _))
    rw [neg_one_mul, neg_neg, w.one] at e
    have := w.nonneg (-1)
    nlinarith
  rw [neg_eq_neg_one_mul, w.mul _ (neg_mem (one_mem _)) _ hx, h1, one_mul]

theorem sum_mem_and_toFun_sum_le (w : SeminormPoint vk K) {ι : Type*} (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ M) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mem _, by rw [toFun_zero]; exact hM⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hai := h a (Finset.mem_insert_self a s)
    exact ⟨add_mem hai.1 hs.1, (w.add _ hai.1 _ hs.1).trans (max_le hai.2 hs.2)⟩

theorem toFun_le_one_of_isIntegral (w : SeminormPoint vk K) {C : Subalgebra vk.integer K} (hC : C ≤ closedUnitBall w) {x : K} (hx : x ∈ w.R)
    (hi : IsIntegral C x) : w.v x ≤ 1 := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  obtain ⟨p, hm, hp⟩ := hi
  rw [hm.as_sum] at hp
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hp
  set n := p.natDegree
  have hS := sum_mem_and_toFun_sum_le w (Finset.range n) (fun i => algebraMap C K (p.coeff i) * x ^ i)
    (M := w.v x ^ (n - 1)) (pow_nonneg (w.nonneg x) _) ?_
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0] at hp; simp at hp
    · have e : x ^ n = -(∑ i ∈ Finset.range n, algebraMap C K (p.coeff i) * x ^ i) :=
        eq_neg_of_add_eq_zero_left hp
      have := congrArg w.v e
      rw [toFun_neg w hS.1, toFun_pow w hx] at this
      have : w.v x ^ (n - 1) < w.v x ^ n := pow_lt_pow_right₀ hlt (by omega)
      linarith [hS.2]
  · intro i hi
    have hc : (algebraMap C K (p.coeff i)) ∈ closedUnitBall w := hC (p.coeff i).2
    refine ⟨mul_mem hc.1 (pow_mem hx i), ?_⟩
    rw [w.mul _ hc.1 _ (pow_mem hx i), toFun_pow w hx]
    have h1 : w.v x ^ i ≤ w.v x ^ (n - 1) :=
      pow_le_pow_right₀ hlt.le (by simp only [Finset.mem_range] at hi; omega)
    nlinarith [w.nonneg (algebraMap C K (p.coeff i)), hc.2, pow_nonneg (w.nonneg x) i]

theorem closedUnitBall_le_support (w : SeminormPoint vk K) : closedUnitBall w ≤ w.R := fun _ hy => hy.1

theorem normalizedBlowupChart_le_closedUnitBall (hB : SpecLocalizationProperties vk) (w : SeminormPoint vk K) (hn : IsNormal w.R) {A : Subalgebra vk.integer K} {S : Set K} {s : K}
    (hA : A ≤ closedUnitBall w) (hS : S ⊆ A) (hs : ∀ t ∈ S, w.v t ≤ w.v s) (hsU : IsUnitIn w.R s) (hpos : 0 < w.v s) :
    normalizedBlowupChart A S s ≤ closedUnitBall w := by
  have hC0 : Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / s) '' S) ≤ closedUnitBall w := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact hA hx
    · have htR : t ∈ w.R := (hA (hS ht)).1
      have hq : t / s ∈ w.R := by rw [div_eq_mul_inv]; exact mul_mem htR hsU.2.2
      refine ⟨hq, ?_⟩
      have e : w.v t = w.v (t / s) * w.v s := by
        rw [← w.mul _ hq _ hsU.1, div_mul_cancel₀ _ hsU.2.1]
      have := hs t ht
      nlinarith [w.nonneg (t / s)]
  unfold normalizedBlowupChart GlobalPrincipalization.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  have hxR : x ∈ w.R := by
    apply hn
    rw [hB.normal_val]
    intro O hO hle
    exact (hB.normal_val.1 hx) O hO ((hC0.trans (closedUnitBall_le_support w)).trans hle)
  exact ⟨hxR, toFun_le_one_of_isIntegral w hC0 hxR hx⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
