import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupLocalizationConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveCenterLocalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace NormalizedBlowupClosedUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

section
variable (w : LocalSeminorm k K)

lemma toFun_zero : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

lemma toFun_neg_one : w.v (-1) = 1 := by
  have h := w.mul (-1) (w.R.neg_mem w.R.one_mem) (-1) (w.R.neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h
  have h0 := w.nonneg (-1)
  nlinarith

lemma toFun_neg {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  rw [neg_eq_neg_one_mul, w.mul _ (w.R.neg_mem w.R.one_mem) _ hx, toFun_neg_one, one_mul]

lemma isUnitIn_of_toFun_ne_zero {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hc
  exact h ((w.supp x hx).2 hc)

lemma toFun_inv {x : K} (hx : IsUnitIn w.R x) : w.v x⁻¹ = (w.v x)⁻¹ := by
  have := w.mul x hx.1 x⁻¹ hx.2.2
  rw [mul_inv_cancel₀ hx.2.1, w.one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

lemma toFun_pow {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

lemma toFun_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht0 : 0 ≤ t) :
    (∀ i ∈ s, f i ∈ w.R) → (∀ i ∈ s, w.v (f i) ≤ t) → w.v (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _; simp [toFun_zero w, ht0]
  | insert a s ha ih =>
    intro hf ht
    rw [Finset.sum_insert ha]
    exact le_trans (w.add _ (hf a (Finset.mem_insert_self _ _)) _
      (w.R.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (max_le (ht a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => ht i (Finset.mem_insert_of_mem hi))))

def closedUnitBall : Subalgebra k K where
  carrier := {x | x ∈ w.R ∧ w.v x ≤ 1}
  mul_mem' {a b} ha hb := ⟨w.R.mul_mem ha.1 hb.1, by
    rw [w.mul a ha.1 b hb.1]; nlinarith [w.nonneg a, w.nonneg b, ha.2, hb.2]⟩
  one_mem' := ⟨w.R.one_mem, le_of_eq w.one⟩
  add_mem' {a b} ha hb := ⟨w.R.add_mem ha.1 hb.1, le_trans (w.add a ha.1 b hb.1) (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨w.R.zero_mem, by rw [toFun_zero]; norm_num⟩
  algebraMap_mem' c := ⟨w.R.algebraMap_mem c, w.triv c⟩

lemma mem_and_toFun_le_of_mem_spanIn {R₀ : Subalgebra k K} (hc : w.IsCentredAt R₀) {S : Set K} (hS : S ⊆ R₀) {t : ℝ} (h0 : 0 ≤ t)
    (ht : ∀ s ∈ S, w.v s ≤ t) {f : K} (hf : f ∈ spanIn R₀ S) : f ∈ R₀ ∧ w.v f ≤ t := by
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, ht x hx⟩
  | zero => exact ⟨R₀.zero_mem, by rw [toFun_zero]; exact h0⟩
  | add x y _ _ hx hy => exact ⟨R₀.add_mem hx.1 hy.1,
      le_trans (w.add x (hc.1 hx.1) y (hc.1 hy.1)) (max_le hx.2 hy.2)⟩
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]
    refine ⟨R₀.mul_mem r.2 hx.1, ?_⟩
    rw [w.mul _ (hc.1 r.2) _ (hc.1 hx.1)]
    have := (hc.2 r r.2).1
    nlinarith [w.nonneg (r : K), w.nonneg x]

lemma mem_closedUnitBall_of_isIntegral (hn : ∀ x : K, IsIntegral w.R x → x ∈ w.R) (A : Subalgebra k K) (hA : A ≤ closedUnitBall w) {x : K}
    (hx : IsIntegral A x) : x ∈ closedUnitBall w := by
  have hAR : A ≤ w.R := fun a ha => (hA ha).1
  obtain ⟨p, hpm, hp⟩ := hx
  have hxR : x ∈ w.R := by
    apply hn
    refine ⟨p.map (Subalgebra.inclusion hAR), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hp
  refine ⟨hxR, ?_⟩
  by_contra hlt
  push Not at hlt
  set n := p.natDegree
  have hsum := hpm.as_sum
  have heq : x ^ n + ∑ i ∈ Finset.range n, ((p.coeff i : A) : K) * x ^ i = 0 := by
    have := hp
    rw [hsum] at this
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum] using this
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at heq; simp at heq
  have hx1 : 1 ≤ w.v x := le_of_lt hlt
  have hmem : ∀ i ∈ Finset.range n, ((p.coeff i : A) : K) * x ^ i ∈ w.R :=
    fun i _ => w.R.mul_mem (hAR (p.coeff i).2) (w.R.pow_mem hxR i)
  have hbd : w.v (∑ i ∈ Finset.range n, ((p.coeff i : A) : K) * x ^ i) ≤ w.v x ^ (n - 1) := by
    refine toFun_sum_le w _ _ (pow_nonneg (w.nonneg x) _) hmem ?_
    intro i hi
    rw [w.mul _ (hAR (p.coeff i).2) _ (w.R.pow_mem hxR i), toFun_pow w hxR]
    have hc := (hA (p.coeff i).2).2
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    have h1 : w.v x ^ i ≤ w.v x ^ (n - 1) := pow_le_pow_right₀ hx1 hi'
    nlinarith [w.nonneg ((p.coeff i : A) : K), pow_nonneg (w.nonneg x) i]
  have hxn : x ^ n = -∑ i ∈ Finset.range n, ((p.coeff i : A) : K) * x ^ i :=
    eq_neg_of_add_eq_zero_left heq
  have hv : w.v (x ^ n) = w.v x ^ n := toFun_pow w hxR n
  rw [hxn, toFun_neg w (w.R.sum_mem hmem)] at hv
  have hpos : 0 < w.v x ^ (n - 1) := pow_pos (by linarith) _
  have e : w.v x ^ n = w.v x ^ (n - 1) * w.v x := by
    rw [← pow_succ]; congr 1; omega
  nlinarith

end

theorem exists_isCentredAt_mem_normalizedBlowup (W : PointSpace k K) (J : IdealSheaf k K) (w : LocalSeminorm k K) (R₀ : Subalgebra k K) (S : Set K)
    (hR₀ : R₀ ∈ W) (hc : w.IsCentredAt R₀) (hS : S.Finite) (hSR : S ⊆ R₀) (hJ : J R₀ = spanIn R₀ S)
    (hne : ∃ s ∈ S, w.v s ≠ 0) (hn : ∀ x : K, IsIntegral w.R x → x ∈ w.R) :
    ∃ R ∈ normalizedBlowup W J, w.IsCentredAt R := by
  obtain ⟨s₀, hs₀, hs₀v⟩ := hne
  obtain ⟨j, hjS, hjmax⟩ := Set.exists_max_image S w.v hS ⟨s₀, hs₀⟩
  have hjR : j ∈ w.R := hc.1 (hSR hjS)
  have hj0 : w.v j ≠ 0 := by
    have := hjmax s₀ hs₀; have := w.nonneg s₀
    intro h; apply hs₀v; linarith
  have hjpos : 0 < w.v j := lt_of_le_of_ne (w.nonneg j) (Ne.symm hj0)
  have hjU : IsUnitIn w.R j := isUnitIn_of_toFun_ne_zero w hjR hj0
  have hjne : j ≠ 0 := hjU.2.1
  have hjJ : j ∈ J R₀ := by rw [hJ]; exact Submodule.subset_span hjS
  have hJle : ∀ f ∈ J R₀, f ∈ R₀ ∧ w.v f ≤ w.v j := by
    intro f hf; rw [hJ] at hf; exact mem_and_toFun_le_of_mem_spanIn w hc hSR (w.nonneg j) hjmax hf
  set A' := Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' J R₀) with hA'def
  have hA' : A' ≤ closedUnitBall w := by
    rw [hA'def, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact ⟨hc.1 hx, (hc.2 x hx).1⟩
    · obtain ⟨hfR, hfv⟩ := hJle f hf
      have hfR' := hc.1 hfR
      refine ⟨?_, ?_⟩
      · show f / j ∈ w.R
        rw [div_eq_mul_inv]; exact w.R.mul_mem hfR' hjU.2.2
      · show w.v (f / j) ≤ 1
        rw [div_eq_mul_inv, w.mul _ hfR' _ hjU.2.2, toFun_inv w hjU]
        rw [← div_eq_mul_inv, div_le_one hjpos]; exact hfv
  set A := ToricExtension.normalization A' with hAdef
  have hA : A ≤ closedUnitBall w := by
    rw [hAdef, ToricExtension.normalization, Algebra.adjoin_le_iff]
    intro x hx; exact mem_closedUnitBall_of_isIntegral w hn A' hA' hx
  have hA'A : A' ≤ A := by
    intro x hx
    rw [hAdef, ToricExtension.normalization]
    apply Algebra.subset_adjoin
    exact isIntegral_algebraMap (R := A') (A := K) (x := ⟨x, hx⟩)
  let q : Ideal A :=
    { carrier := {a | w.v (a : K) < 1}
      add_mem' := by
        intro a b ha hb
        exact lt_of_le_of_lt (w.add _ (hA a.2).1 _ (hA b.2).1) (max_lt ha hb)
      zero_mem' := by show w.v 0 < 1; rw [toFun_zero]; norm_num
      smul_mem' := by
        intro c a ha
        show w.v ((c : K) * (a : K)) < 1
        rw [w.mul _ (hA c.2).1 _ (hA a.2).1]
        have h1 := (hA c.2).2
        have h2 : w.v (a : K) < 1 := ha
        nlinarith [w.nonneg (c : K), w.nonneg (a : K)] }
  have hqmem : ∀ a : A, a ∈ q ↔ w.v (a : K) < 1 := fun a => Iff.rfl
  have hq : q.IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, hqmem]; simp [w.one]
    · intro a b hab
      rw [hqmem] at hab; rw [hqmem, hqmem]
      have e : ((a * b : A) : K) = (a : K) * (b : K) := rfl
      rw [e, w.mul _ (hA a.2).1 _ (hA b.2).1] at hab
      by_contra h; push Not at h
      nlinarith [h.1, h.2]
  set R := localizationAt A q with hRdef
  have hout : ∀ b : A, b ∉ q → w.v (b : K) = 1 ∧ IsUnitIn w.R (b : K) := by
    intro b hb
    rw [hqmem] at hb; push Not at hb
    have h1 : w.v (b : K) = 1 := le_antisymm (hA b.2).2 hb
    exact ⟨h1, isUnitIn_of_toFun_ne_zero w (hA b.2).1 (by rw [h1]; norm_num)⟩
  have hRball : R ≤ closedUnitBall w := by
    rw [hRdef, localizationAt, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hA hx
    · obtain ⟨h1, hU⟩ := hout b hb
      exact ⟨hU.2.2, by rw [toFun_inv w hU, h1]; norm_num⟩
  have hAR : A ≤ R := by
    intro x hx; rw [hRdef, localizationAt]; exact Algebra.subset_adjoin (Or.inl hx)
  have hcen : w.IsCentredAt R := by
    refine ⟨fun x hx => (hRball hx).1, fun f hf => ⟨(hRball hf).2, ?_⟩⟩
    constructor
    · intro hlt hU
      have h2 := (hRball hU.2.2).2
      have hm := w.mul f (hRball hf).1 f⁻¹ (hRball hU.2.2).1
      rw [mul_inv_cancel₀ hU.2.1, w.one] at hm
      nlinarith [w.nonneg f, w.nonneg f⁻¹]
    · intro hnU
      by_contra hge; push Not at hge
      have hf1 : w.v f = 1 := le_antisymm (hRball hf).2 hge
      obtain ⟨a, s, hs, hfs⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.exists_mul_eq_of_mem_localizationAt A q hq hf
      obtain ⟨hs1, -⟩ := hout s hs
      have ha1 : w.v (a : K) = 1 := by
        rw [← hfs, w.mul _ (hRball hf).1 _ (hA s.2).1, hf1, hs1, one_mul]
      have ha : a ∉ q := by rw [hqmem, ha1]; norm_num
      have hf0 : f ≠ 0 := by intro h; rw [h, toFun_zero] at hf1; norm_num at hf1
      have ha0 : (a : K) ≠ 0 := by intro h; rw [h, toFun_zero] at ha1; norm_num at ha1
      apply hnU
      refine ⟨hf, hf0, ?_⟩
      have hs0 : (s : K) ≠ 0 := by intro h; rw [h, toFun_zero] at hs1; norm_num at hs1
      have e : f⁻¹ = (s : K) * (a : K)⁻¹ := by
        rw [← hfs, mul_inv, mul_left_comm, mul_inv_cancel₀ hs0, mul_one]
      rw [e]
      refine R.mul_mem (hAR s.2) ?_
      rw [hRdef, localizationAt]; exact Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)
  refine ⟨R, ⟨R₀, hR₀, j, hjJ, hjne, A, rfl, ⟨q, hq, rfl⟩, ?_, ?_⟩, hcen⟩
  · intro x hx
    exact hAR (hA'A (Algebra.subset_adjoin (Or.inl hx)))
  · rintro f ⟨hfR₀, hfU⟩
    have hfR : f ∈ R := hAR (hA'A (Algebra.subset_adjoin (Or.inl hfR₀)))
    refine ⟨hfR, ?_⟩
    have hlt : w.v f < 1 := ((hc.2 f hfR₀).2).2 hfU
    exact ((hcen.2 f hfR).2).1 hlt

end NormalizedBlowupClosedUnitBall
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
