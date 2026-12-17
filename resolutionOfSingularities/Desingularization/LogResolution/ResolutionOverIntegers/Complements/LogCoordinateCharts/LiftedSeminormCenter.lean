import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LiftedSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Polynomial
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

lemma apply_zero (w : LocalSeminorm k K) : w.v 0 = 0 := (w.supp 0 (zero_mem _)).2 (fun h => h.2.1 rfl)

lemma sum_mem_point_and_apply_sum_le (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ w.R) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i ∈ s, w.v (f i) ≤ c) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨zero_mem _, by rw [apply_zero]; exact hc0⟩
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    obtain ⟨h1, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    have ha := hf a (Finset.mem_insert_self a s)
    exact ⟨add_mem ha h1, (w.add _ ha _ h1).trans (max_le (hc a (Finset.mem_insert_self a s)) h2)⟩

lemma apply_le_one_of_isIntegral (w : LocalSeminorm k K) {C : Subalgebra k K} (hC : C ≤ w.R) (hC1 : ∀ c ∈ C, w.v c ≤ 1) {x : K}
    (hx : x ∈ w.R) (hi : IsIntegral C x) : w.v x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hi
  by_contra hlt0
  have hlt : 1 < w.v x := lt_of_not_ge hlt0
  have vpow : ∀ m : ℕ, w.v (x ^ m) = w.v x ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, w.one]
    | succ m ih => rw [pow_succ, w.mul _ (pow_mem hx m) _ hx, ih, pow_succ]
  have hm1 : (-1 : K) ∈ w.R := neg_mem (one_mem _)
  have vm1 : w.v (-1 : K) = 1 := by
    have h := w.mul _ hm1 _ hm1
    rw [neg_one_mul, neg_neg, w.one] at h
    have h0 := w.nonneg (-1 : K)
    nlinarith
  have vneg : ∀ y ∈ w.R, w.v (-y) = w.v y := by
    intro y hy
    have e : -y = (-1 : K) * y := by ring
    rw [e, w.mul _ hm1 _ hy, vm1, one_mul]
  set n := p.natDegree
  have hn : n ≠ 0 := by
    intro h0
    have : p = 1 := eq_one_of_monic_natDegree_zero hm h0
    rw [this, eval₂_one] at hp
    exact one_ne_zero hp
  have hsum : p.eval₂ (algebraMap C K) x = x ^ n + ∑ i ∈ Finset.range n, (p.coeff i : K) * x ^ i := by
    conv_lhs => rw [hm.as_sum]
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [eval₂_mul, eval₂_C, eval₂_X_pow]
    rfl
  rw [hsum] at hp
  have hx1 : 1 ≤ w.v x := hlt.le
  obtain ⟨hSR, hSv⟩ := sum_mem_point_and_apply_sum_le w (Finset.range n) (fun i => (p.coeff i : K) * x ^ i)
    (fun i _ => mul_mem (hC (p.coeff i).2) (pow_mem hx i)) (c := w.v x ^ (n - 1))
    (pow_nonneg (w.nonneg x) _)
    (fun i hi => by
      rw [w.mul _ (hC (p.coeff i).2) _ (pow_mem hx i), vpow i]
      have h1 := hC1 _ (p.coeff i).2
      have h2 : w.v x ^ i ≤ w.v x ^ (n - 1) :=
        pow_le_pow_right₀ hx1 (by rw [Finset.mem_range] at hi; omega)
      calc w.v (p.coeff i : K) * w.v x ^ i ≤ 1 * w.v x ^ (n - 1) :=
            mul_le_mul h1 h2 (pow_nonneg (w.nonneg x) _) zero_le_one
        _ = _ := one_mul _)
  have he : x ^ n = -(∑ i ∈ Finset.range n, (p.coeff i : K) * x ^ i) := eq_neg_of_add_eq_zero_left hp
  have hv : w.v (x ^ n) ≤ w.v x ^ (n - 1) := by
    rw [he, vneg _ hSR]
    exact hSv
  rw [vpow n] at hv
  have : w.v x ^ (n - 1) < w.v x ^ n := pow_lt_pow_right₀ hlt (by omega)
  linarith

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
