import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherenceOfIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Mathlib.RingTheory.Smooth.AdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc NNReal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 (fun h => h.2.1 rfl)

theorem toFun_pow {w : LocalSeminorm k K} {x : K} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow hx n, pow_succ]

theorem toFun_neg {w : LocalSeminorm k K} {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have hm : (-1 : K) ∈ w.R := neg_mem (one_mem _)
  have h1 : w.v (-1) = 1 := by
    have e := w.mul (-1) hm (-1) hm
    rw [neg_one_mul, neg_neg, w.one] at e
    nlinarith [w.nonneg (-1)]
  rw [neg_eq_neg_one_mul, w.mul _ hm _ hx, h1, one_mul]

theorem sum_mem_and_toFun_sum_le {w : LocalSeminorm k K} {ι : Type*} {t : ℝ} (ht : 0 ≤ t) (s : Finset ι) (F : ι → K)
    (h : ∀ i ∈ s, F i ∈ w.R ∧ w.v (F i) ≤ t) : (∑ i ∈ s, F i) ∈ w.R ∧ w.v (∑ i ∈ s, F i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [toFun_zero w, ht]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨add_mem h1.1 h2.1, le_trans (w.add _ h1.1 _ h2.1) (max_le h1.2 h2.2)⟩

theorem sum_mem_and_toFun_sum_lt {w : LocalSeminorm k K} {M : ℝ} (hM : 0 < M) {s : Finset ℕ} {F : ℕ → K}
    (h : ∀ i ∈ s, F i ∈ w.R ∧ w.v (F i) < M) : (∑ i ∈ s, F i) ∈ w.R ∧ w.v (∑ i ∈ s, F i) < M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [toFun_zero w, hM]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨add_mem h1.1 h2.1, lt_of_le_of_lt (w.add _ h1.1 _ h2.1) (max_lt h1.2 h2.2)⟩

theorem mem_point_and_toFun_le_pow_of_mem_span_pow (w : LocalSeminorm k K) (R : Subalgebra k K) (hR : ∀ x ∈ R, x ∈ w.R ∧ w.v x ≤ 1) {I : Set K}
    (hI : I ⊆ w.R) {t : ℝ} (ht : 0 ≤ t) (hv : ∀ g ∈ I, w.v g ≤ t) :
    ∀ j : ℕ, ∀ x ∈ (Submodule.span R I ^ j : Submodule R K), x ∈ w.R ∧ w.v x ≤ t ^ j := by
  have hv0 : w.v 0 = 0 := toFun_zero w
  let B : ℕ → Submodule R K := fun j =>
    { carrier := {x | x ∈ w.R ∧ w.v x ≤ t ^ j}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, (w.add _ ha.1 _ hb.1).trans (max_le ha.2 hb.2)⟩
      zero_mem' := ⟨zero_mem _, by rw [hv0]; exact pow_nonneg ht j⟩
      smul_mem' := fun r x hx => by
        refine ⟨mul_mem (hR _ r.2).1 hx.1, ?_⟩
        show w.v ((r : K) * x) ≤ t ^ j
        rw [w.mul _ (hR _ r.2).1 _ hx.1]
        calc w.v r * w.v x ≤ 1 * w.v x := mul_le_mul_of_nonneg_right (hR _ r.2).2 (w.nonneg _)
          _ ≤ t ^ j := by rw [one_mul]; exact hx.2 }
  have h0 : (1 : Submodule R K) ≤ B 0 := fun x hx => by
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    exact ⟨(hR _ r.2).1, by rw [pow_zero]; exact (hR _ r.2).2⟩
  have h1 : Submodule.span R I ≤ B 1 :=
    Submodule.span_le.2 fun x hx => ⟨hI hx, by rw [pow_one]; exact hv x hx⟩
  have hm : ∀ a b, B a * B b ≤ B (a + b) := fun a b => Submodule.mul_le.2 fun x hx y hy => by
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    show w.v (x * y) ≤ t ^ (a + b)
    rw [w.mul _ hx.1 _ hy.1, pow_add]
    exact mul_le_mul hx.2 hy.2 (w.nonneg _) (pow_nonneg ht _)
  intro j
  induction j with
  | zero => intro x hx; rw [pow_zero] at hx; exact h0 hx
  | succ j ih =>
    intro x hx
    rw [pow_succ] at hx
    exact hm j 1 (mul_le_mul' (fun y hy => ih y hy) h1 hx)

theorem toFun_le_of_mem_idealIntegralClosure (w : LocalSeminorm k K) (R : Subalgebra k K) (hR : ∀ x ∈ R, x ∈ w.R ∧ w.v x ≤ 1) {I : Set K} {f : K}
    (hI : I ⊆ w.R) (hf : f ∈ w.R) (hfi : f ∈ idealIntegralClosure R I) {t : ℝ} (ht : 0 ≤ t) (hv : ∀ g ∈ I, w.v g ≤ t) :
    w.v f ≤ t := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, cc, hn, hc, he⟩ := hfi
  have hpos : 0 < w.v f := lt_of_le_of_lt ht hlt
  have hb := mem_point_and_toFun_le_pow_of_mem_span_pow w R hR hI ht hv
  have hsum := sum_mem_and_toFun_sum_lt (w := w) (M := w.v f ^ n) (pow_pos hpos n) (s := Finset.range n)
    (F := fun i => cc (n - i) * f ^ i) fun i hi => by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨h1, h2⟩ := hb (n - i) _ (hc (n - i))
      refine ⟨mul_mem h1 (pow_mem hf i), ?_⟩
      rw [w.mul _ h1 _ (pow_mem hf i), toFun_pow hf i]
      calc w.v (cc (n - i)) * w.v f ^ i ≤ t ^ (n - i) * w.v f ^ i :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg (w.nonneg _) _)
        _ < w.v f ^ (n - i) * w.v f ^ i :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt ht (by omega)) (pow_pos hpos _)
        _ = w.v f ^ n := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  have e2 : f ^ n = - ∑ i ∈ Finset.range n, cc (n - i) * f ^ i := eq_neg_of_add_eq_zero_left he
  have := hsum.2
  rw [← toFun_neg hsum.1, ← e2, toFun_pow hf] at this
  exact lt_irrefl _ this

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair
