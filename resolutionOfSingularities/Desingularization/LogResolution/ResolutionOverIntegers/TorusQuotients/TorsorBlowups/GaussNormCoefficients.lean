import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ExtendedGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroRootGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubalgebraLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousElements
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem coeff_mul_pow_le_gaussNorm (w : LocalSeminorm k K) {t : ℝ} (ht : 0 ≤ t) (P : (w.R)[X]) (i : ℕ) : w.v (P.coeff i : K) * t ^ i ≤ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint.gaussNorm w t P := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint.gaussNorm
  have h := Polynomial.le_gaussNorm (residueAbsoluteValue w) (P.map (Ideal.Quotient.mk (supportIdeal w))) ht i
  rwa [coeff_map, residueAbsoluteValue_mk] at h

theorem exists_gaussNorm_eq_coeff_mul_pow (w : LocalSeminorm k K) (t : ℝ) (P : (w.R)[X]) : ∃ i, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint.gaussNorm w t P = w.v (P.coeff i : K) * t ^ i := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint.gaussNorm
  obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (residueAbsoluteValue w) t (P.map (Ideal.Quotient.mk (supportIdeal w)))
  exact ⟨i, by rw [hi, coeff_map, residueAbsoluteValue_mk]⟩

theorem laurentSum_mem_and_gaussValuation_eq_max (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T) (S : Finset ℤ) (F : ℤ → K)
    (hF : ∀ n ∈ S, F n ∈ w.R) :
    (∑ n ∈ S, algebraMap K K' (F n) * T ^ n) ∈ gaussPointSupport w t ht T hT ∧
    (∀ n ∈ S, w.v (F n) * t ^ n ≤ gaussValue w t ht T hT (∑ n ∈ S, algebraMap K K' (F n) * T ^ n)) ∧
    (S.Nonempty → ∃ n ∈ S, gaussValue w t ht T hT (∑ n ∈ S, algebraMap K K' (F n) * T ^ n) = w.v (F n) * t ^ n) := by
  classical
  set G := gaussPoint w t ht T hT with hG
  have hT0 : T ≠ 0 := ne_zero_of_transcendental hT
  have hTm : ∀ n : ℤ, T ^ n ∈ gaussPointSupport w t ht T hT := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]
      exact pow_mem (gaussValue_generator w ht hT).1 m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_mem (gaussValue_generator_inv w ht hT).1 m
  have hterm : ∀ n ∈ S, algebraMap K K' (F n) * T ^ n ∈ gaussPointSupport w t ht T hT :=
    fun n hn => mul_mem (gaussValue_algebraMap_of_mem w ht hT (hF n hn)).1 (hTm n)
  set b := ∑ n ∈ S, algebraMap K K' (F n) * T ^ n with hb
  have hbO : b ∈ gaussPointSupport w t ht T hT := Subalgebra.sum_mem _ hterm
  refine ⟨hbO, ?_⟩
  set N : ℕ := ∑ n ∈ S, n.natAbs with hN
  have hNn : ∀ n ∈ S, 0 ≤ n + N := by
    intro n hn
    have : n.natAbs ≤ N := Finset.single_le_sum (f := fun n : ℤ => n.natAbs) (fun _ _ => Nat.zero_le _) hn
    omega
  let F' : ℤ → w.R := fun n => if h : F n ∈ w.R then ⟨F n, h⟩ else 0
  have hF' : ∀ n ∈ S, (F' n : K) = F n := fun n hn => by simp [F', hF n hn]
  set P : (w.R)[X] := ∑ n ∈ S, Polynomial.monomial (n + N).toNat (F' n) with hP
  have hev : evalAt w T P = b * T ^ N := by
    rw [hP, hb, Finset.sum_mul]
    simp only [evalAt, eval₂_finsetSum, eval₂_monomial]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [supportToExtension_apply, hF' n hn, mul_assoc]
    congr 1
    rw [← zpow_natCast, Int.toNat_of_nonneg (hNn n hn), zpow_add₀ hT0, zpow_natCast]
  have hvb : gaussValue w t ht T hT (b * T ^ N) = gaussValue w t ht T hT b * t ^ N := by
    have e := G.mul _ hbO _ (pow_mem (gaussValue_generator w ht hT).1 N)
    rw [gaussPoint_apply, gaussPoint_apply, gaussPoint_apply] at e
    rw [e]
    have ep := RadiusTorsor.toFun_pow G (gaussValue_generator w ht hT).1 N
    rw [gaussPoint_apply, gaussPoint_apply] at ep
    rw [ep, (gaussValue_generator w ht hT).2]
  have hgN : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint.gaussNorm w t P = gaussValue w t ht T hT b * t ^ N := by rw [← gaussValue_evalAt w ht hT, hev, hvb]
  have htN : 0 < t ^ N := pow_pos ht N
  have hcoef : ∀ m ∈ S, (P.coeff (m + N).toNat : K) = F m := by
    intro m hm
    rw [hP, finsetSum_coeff, Finset.sum_eq_single m]
    · rw [Polynomial.coeff_monomial_apply, if_pos rfl, hF' m hm]
    · intro n hn hnm
      rw [Polynomial.coeff_monomial_apply, if_neg]
      intro h
      apply hnm
      have h1 := hNn n hn
      have h2 := hNn m hm
      omega
    · intro h; exact absurd hm h
  have hpw : ∀ m ∈ S, t ^ (m + N).toNat = t ^ m * t ^ N := by
    intro m hm
    rw [← zpow_natCast, Int.toNat_of_nonneg (hNn m hm), zpow_add₀ ht.ne', zpow_natCast]
  have hle : ∀ n ∈ S, w.v (F n) * t ^ n ≤ gaussValue w t ht T hT b := by
    intro n hn
    have h := coeff_mul_pow_le_gaussNorm w ht.le P (n + N).toNat
    rw [hcoef n hn, hgN, hpw n hn, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h htN
  refine ⟨hle, fun hne => ?_⟩
  obtain ⟨i, hi⟩ := exists_gaussNorm_eq_coeff_mul_pow w t P
  by_cases hc : ∃ m ∈ S, (m + N).toNat = i
  · obtain ⟨m, hm, rfl⟩ := hc
    refine ⟨m, hm, ?_⟩
    rw [hcoef m hm, hgN, hpw m hm, ← mul_assoc] at hi
    exact mul_right_cancel₀ htN.ne' hi
  · push Not at hc
    have h0 : (P.coeff i : K) = 0 := by
      rw [hP, finsetSum_coeff, Finset.sum_eq_zero]
      · rfl
      · intro n hn; rw [Polynomial.coeff_monomial_apply, if_neg (hc n hn)]
    rw [h0, RadiusTorsor.toFun_zero w, zero_mul, hgN] at hi
    have hb0 : gaussValue w t ht T hT b = 0 := by
      rcases mul_eq_zero.1 hi with h | h
      · exact h
      · exact absurd h htN.ne'
    obtain ⟨n, hn⟩ := hne
    refine ⟨n, hn, le_antisymm ?_ (hb0 ▸ hle n hn)⟩
    rw [hb0]; exact mul_nonneg (w.nonneg _) (zpow_nonneg ht.le _)

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
