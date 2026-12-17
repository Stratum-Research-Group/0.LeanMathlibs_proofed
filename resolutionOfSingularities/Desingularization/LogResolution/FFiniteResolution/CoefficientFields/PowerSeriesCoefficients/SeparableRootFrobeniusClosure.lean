import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PPowerSpanLocalized
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace FrobeniusPolynomial

variable {Ω : Type u} [Field Ω]

private theorem coeff_X_sub_C_pow_succ_self (a : Ω) (n : ℕ) :
    ((X - C a) ^ (n + 1)).coeff n = -(a * ((n : Ω) + 1)) := by
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, Nat.choose_succ_self_right]
  simp only [Nat.add_sub_cancel_left, pow_one]
  push_cast
  ring

private theorem pow_pred_mul_derivative_modByMonic_X_pow_sub_C (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] (f : Polynomial Ω) (a : Ω) (hf : f.eval a = 0) :
    (f ^ (p - 1) * derivative f) %ₘ (X ^ p - C (a ^ p)) =
      C (((derivative f).eval a) ^ p) * (X - C a) ^ (p - 1) := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  obtain ⟨g, hg⟩ : X - C a ∣ f := dvd_iff_isRoot.mpr hf
  have hgd : g.eval a = (derivative f).eval a := by
    rw [hg, derivative_mul]; simp
  have hu : (g ^ (p - 1) * derivative f).eval a = ((derivative f).eval a) ^ p := by
    rw [eval_mul, eval_pow, hgd, ← pow_succ, Nat.sub_add_cancel hp1]
  obtain ⟨m, hm⟩ : X - C a ∣ g ^ (p - 1) * derivative f - C ((g ^ (p - 1) * derivative f).eval a) :=
    X_sub_C_dvd_sub_C_eval
  rw [hu] at hm
  have hq : X ^ p - C (a ^ p) = (X - C a) ^ p := by
    rw [sub_pow_char, C_pow]
  have hmon : ((X - C a) ^ p).Monic := (monic_X_sub_C a).pow p
  rw [hq]
  refine (div_modByMonic_unique m _ hmon ⟨?_, ?_⟩).2
  · have e : (X - C a) ^ p = (X - C a) ^ (p - 1) * (X - C a) := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    have hf' : f ^ (p - 1) = (X - C a) ^ (p - 1) * g ^ (p - 1) := by rw [hg, mul_pow]
    rw [e, hf']
    linear_combination (-(X - C a) ^ (p - 1)) * hm
  · apply degree_lt_degree
    have h2 : ((X - C a) ^ p).natDegree = p := by
      rw [(monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one]
    have h1 : ((X - C a) ^ (p - 1)).natDegree = p - 1 := by
      rw [(monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [h2]
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)

end FrobeniusPolynomial

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FrobeniusPolynomial in
theorem separableRootMemFrobeniusClosure (p : ℕ) [hp : Fact p.Prime] : SeparableRootMemFrobeniusClosure.{u} p := by
  intro Ω _ _ f a hf hd
  set d := (derivative f).eval a with hd_def
  set S := Subring.closure (Set.range f.coeff ∪ {a ^ p, d⁻¹ ^ p})
  have h2 : 2 ≤ p := hp.out.two_le
  have has : a ^ p ∈ S := Subring.subset_closure (Or.inr (Or.inl rfl))
  have hdS : d⁻¹ ^ p ∈ S := Subring.subset_closure (Or.inr (Or.inr rfl))
  obtain ⟨fS, hfS⟩ : ∃ q : S[X], q.map S.subtype = f := by
    refine (mem_lifts f).1 ((lifts_iff_coeff_lifts f).2 fun n => ?_)
    exact ⟨⟨f.coeff n, Subring.subset_closure (Or.inl ⟨n, rfl⟩)⟩, rfl⟩
  set qS : S[X] := X ^ p - C ⟨a ^ p, has⟩
  have hqmon : qS.Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have hqmap : qS.map S.subtype = X ^ p - C (a ^ p) := by
    simp [qS, Polynomial.map_sub, Polynomial.map_pow]
  have hmap : ((fS ^ (p - 1) * derivative fS) %ₘ qS).map S.subtype =
      (f ^ (p - 1) * derivative f) %ₘ (X ^ p - C (a ^ p)) := by
    rw [map_modByMonic _ hqmon, Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hfS, hqmap]
  have hmem : ((f ^ (p - 1) * derivative f) %ₘ (X ^ p - C (a ^ p))).coeff (p - 2) ∈ S := by
    rw [← hmap, coeff_map]; exact SetLike.coe_mem _
  have hval : ((f ^ (p - 1) * derivative f) %ₘ (X ^ p - C (a ^ p))).coeff (p - 2) = d ^ p * a := by
    rw [pow_pred_mul_derivative_modByMonic_X_pow_sub_C p f a hf, coeff_C_mul]
    have e1 : p - 1 = (p - 2) + 1 := by omega
    rw [e1, coeff_X_sub_C_pow_succ_self]
    have h0 : ((p - 2 + 2 : ℕ) : Ω) = 0 := by
      rw [Nat.sub_add_cancel h2]; exact CharP.cast_eq_zero Ω p
    push_cast at h0
    linear_combination (-(d ^ p * a)) * h0
  rw [hval] at hmem
  have : a = d⁻¹ ^ p * (d ^ p * a) := by
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hd)]
  rw [this]
  exact S.mul_mem hdS hmem

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
