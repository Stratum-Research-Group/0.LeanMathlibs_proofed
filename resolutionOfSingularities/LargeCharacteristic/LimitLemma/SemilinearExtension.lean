import LargeCharacteristic.LimitLemma.SemilinearFrobenius
import LargeCharacteristic.LimitLemma.SemilinearShift

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

def semilinearRing : Subring S.BB where
  carrier := {f | ∃ m : ℕ, ∃ u : Fin S.semilinearRank → S.Lam,
    C (S.semilinearLam ^ m) * f = S.semilinearSum 1 u}
  zero_mem' := ⟨0, 0, by rw [mul_zero, semilinearSum_zero]⟩
  one_mem' := ⟨0, fun l => C (S.semilinearBasis.repr 1 l), by
    rw [pow_zero, map_one, mul_one, ← semilinearSum_const]
    simp⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨m, u, hu⟩ := hf
    obtain ⟨m', v, hv⟩ := hg
    refine ⟨m + m', fun i => C (PowerSeries.X ^ m') * u i + C (PowerSeries.X ^ m) * v i, ?_⟩
    calc C (S.semilinearLam ^ (m + m')) * (f + g)
        = C (S.semilinearLam ^ m') * (C (S.semilinearLam ^ m) * f) +
          C (S.semilinearLam ^ m) * (C (S.semilinearLam ^ m') * g) := by
          rw [pow_add, map_mul]
          ring
      _ = _ := by
          rw [hu, hv, semilinearSum_lam, semilinearSum_lam, ← semilinearSum_add]
          rfl
  neg_mem' := by
    intro f hf
    obtain ⟨m, u, hu⟩ := hf
    exact ⟨m, -u, by rw [mul_neg, hu, semilinearSum_neg]⟩
  mul_mem' := by
    intro f g hf hg
    obtain ⟨m, u, hu⟩ := hf
    obtain ⟨m', v, hv⟩ := hg
    refine ⟨m + m', fun l => ∑ i, ∑ j, C (S.semilinearCoeff i j l) * (u i * v j), ?_⟩
    calc C (S.semilinearLam ^ (m + m')) * (f * g)
        = (C (S.semilinearLam ^ m) * f) * (C (S.semilinearLam ^ m') * g) := by
          rw [pow_add, map_mul]
          ring
      _ = _ := by rw [hu, hv, semilinearSum_mul]

theorem semilinearRing_io_mem (g : S.Lam) : S.io g ∈ S.semilinearRing :=
  ⟨0, _, by
    rw [pow_zero, map_one, one_mul]
    exact S.semilinearSum_io_of 1 S.semilinearTheta_decomp_one g⟩

theorem semilinearRing_C_mem (z : S.K') : (C z : S.BB) ∈ S.semilinearRing := by
  obtain ⟨m, w, hw⟩ := S.semilinearLam_pow_mul_mem z
  exact ⟨m, _, by rw [← map_mul, hw, semilinearSum_const]⟩

theorem semilinearRing_X_mem (j : Fin n) : (X j : S.BB) ∈ S.semilinearRing := by
  have h : (X j : S.BB) = S.io (X j) - C (S.xi j) := by
    rw [S.io_isExpansion.apply_X]
    ring
  rw [h]
  exact S.semilinearRing.sub_mem (S.semilinearRing_io_mem _) (S.semilinearRing_C_mem _)

theorem semilinearRing_map_mem (G : MvPowerSeries (Fin n) S.Oint) :
    MvPowerSeries.map S.valO G ∈ S.semilinearRing := by
  obtain ⟨u, hu⟩ := S.semilinearSum_of_map G
  exact ⟨0, u, by rw [pow_zero, map_one, one_mul, hu]⟩

theorem semilinearRing_coe_mem (P : MvPolynomial (Fin n) S.K') :
    (P : S.BB) ∈ S.semilinearRing := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C]
    exact S.semilinearRing_C_mem a
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add]
    exact S.semilinearRing.add_mem hP hQ
  | mul_X P j hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
    exact S.semilinearRing.mul_mem hP (S.semilinearRing_X_mem j)

theorem semilinearRing_qform [Fact p.Prime] (e : ℕ) {f : S.BB} (hf : f ∈ S.semilinearRing) :
    ∃ m : ℕ, ∃ u : Fin S.semilinearRank → S.Lam,
      C (S.semilinearLam ^ (p ^ e * m)) * f = S.semilinearSum (p ^ e) u := by
  obtain ⟨m, u, hu⟩ := hf
  obtain ⟨N, d, hd⟩ := S.semilinearTheta_qform e
  have h1 : C (S.semilinearLam ^ N) * S.semilinearSum 1 u =
      S.semilinearSum (p ^ e) (fun j => ∑ i, C (d i j) * u i) := by
    calc C (S.semilinearLam ^ N) * S.semilinearSum 1 u
        = ∑ i, C (S.semilinearLam ^ N * S.semilinearTheta i) * S.io (u i) := by
          simp only [semilinearSum, Finset.mul_sum, pow_one, map_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ j, C (S.semilinearTheta j ^ (p ^ e)) * S.io (C (d i j) * u i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hd i, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, semilinear_io_C]
          ring
      _ = _ := by
          rw [Finset.sum_comm]
          simp only [semilinearSum, map_sum, Finset.mul_sum]
  obtain ⟨q', hq'⟩ : ∃ q', p ^ e = q' + 1 :=
    ⟨p ^ e - 1, (Nat.succ_pred_eq_of_pos (pow_pos (Fact.out : p.Prime).pos e)).symm⟩
  refine ⟨m + N, fun j => C (PowerSeries.X ^ (q' * (m + N))) * ∑ i, C (d i j) * u i, ?_⟩
  have hexp : p ^ e * (m + N) = q' * (m + N) + N + m := by rw [hq']; ring
  calc C (S.semilinearLam ^ (p ^ e * (m + N))) * f
      = C (S.semilinearLam ^ (q' * (m + N))) *
          (C (S.semilinearLam ^ N) * (C (S.semilinearLam ^ m) * f)) := by
        rw [hexp, pow_add, pow_add, map_mul, map_mul]
        ring
    _ = _ := by rw [hu, h1, semilinearSum_lam]

theorem semilinearLam_inv_pow_mul (m : ℕ) :
    C (S.semilinearLam⁻¹ ^ m) * C (S.semilinearLam ^ m) = (1 : S.BB) := by
  rw [← map_mul, ← mul_pow, inv_mul_cancel₀ S.semilinearLam_ne_zero, one_pow, map_one]

open Classical in

def semilinearExt (e : ℕ) (Ps : S.Lam →+ S.Lam) (f : S.BB) : S.BB :=
  if h : ∃ m : ℕ, ∃ u : Fin S.semilinearRank → S.Lam,
      C (S.semilinearLam ^ (p ^ e * m)) * f = S.semilinearSum (p ^ e) u then
    C (S.semilinearLam⁻¹ ^ h.choose) *
      S.semilinearSum 1 (fun i => Ps (h.choose_spec.choose i))
  else 0

variable {S}

theorem semilinearExt_Ps_lam {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) (m : ℕ) (g : S.Lam) :
    Ps (C (PowerSeries.X ^ (p ^ e * m)) * g) = C (PowerSeries.X ^ m) * Ps g := by
  rw [← hPs, ← map_pow, ← pow_mul, mul_comm m]

theorem semilinearExt_unique [Fact p.Prime] {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) {f : S.BB} {m m' : ℕ}
    {u u' : Fin S.semilinearRank → S.Lam}
    (hf : C (S.semilinearLam ^ (p ^ e * m)) * f = S.semilinearSum (p ^ e) u)
    (hf' : C (S.semilinearLam ^ (p ^ e * m')) * f = S.semilinearSum (p ^ e) u') :
    C (S.semilinearLam⁻¹ ^ m') * S.semilinearSum 1 (fun i => Ps (u' i)) =
      C (S.semilinearLam⁻¹ ^ m) * S.semilinearSum 1 (fun i => Ps (u i)) := by
  have key : (fun i => C (PowerSeries.X ^ (p ^ e * m)) * u' i) =
      fun i => C (PowerSeries.X ^ (p ^ e * m')) * u i := by
    have h0 : S.semilinearSum (p ^ e) ((fun i => C (PowerSeries.X ^ (p ^ e * m)) * u' i) -
        fun i => C (PowerSeries.X ^ (p ^ e * m')) * u i) = 0 := by
      rw [semilinearSum_sub, ← semilinearSum_lam, ← semilinearSum_lam, ← hf, ← hf', sub_eq_zero]
      ring
    exact sub_eq_zero.1 (S.semilinearSum_eq_zero e h0)
  have h3 : C (S.semilinearLam ^ m) * S.semilinearSum 1 (fun i => Ps (u' i)) =
      C (S.semilinearLam ^ m') * S.semilinearSum 1 (fun i => Ps (u i)) := by
    rw [semilinearSum_lam, semilinearSum_lam]
    congr 1
    funext i
    rw [← semilinearExt_Ps_lam hPs, ← semilinearExt_Ps_lam hPs]
    exact congrArg Ps (congrFun key i)
  linear_combination (-(C (S.semilinearLam⁻¹ ^ m') * S.semilinearSum 1 (fun i => Ps (u' i)))) *
      S.semilinearLam_inv_pow_mul m +
    (C (S.semilinearLam⁻¹ ^ m') * C (S.semilinearLam⁻¹ ^ m)) * h3 +
    (C (S.semilinearLam⁻¹ ^ m) * S.semilinearSum 1 (fun i => Ps (u i))) *
      S.semilinearLam_inv_pow_mul m'

theorem semilinearExt_eq [Fact p.Prime] {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) {f : S.BB} {m : ℕ}
    {u : Fin S.semilinearRank → S.Lam}
    (hf : C (S.semilinearLam ^ (p ^ e * m)) * f = S.semilinearSum (p ^ e) u) :
    S.semilinearExt e Ps f = C (S.semilinearLam⁻¹ ^ m) * S.semilinearSum 1 (fun i => Ps (u i)) := by
  classical
  have hex : ∃ m : ℕ, ∃ u : Fin S.semilinearRank → S.Lam,
      C (S.semilinearLam ^ (p ^ e * m)) * f = S.semilinearSum (p ^ e) u := ⟨m, u, hf⟩
  rw [semilinearExt, dif_pos hex]
  exact semilinearExt_unique hPs hf hex.choose_spec.choose_spec

theorem semilinearExt_io [Fact p.Prime] {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) (g : S.Lam) :
    S.semilinearExt e Ps (S.io g) = S.io (Ps g) := by
  have h := S.semilinearSum_io_of (p ^ e) (S.semilinearTheta_decomp_pow e) g
  rw [semilinearExt_eq hPs (m := 0) (by rw [mul_zero, pow_zero, map_one, one_mul]; exact h)]
  rw [pow_zero, map_one, one_mul, S.semilinearSum_io_of 1 S.semilinearTheta_decomp_one (Ps g)]
  congr 1
  funext l
  rw [hPs, pow_one]

theorem semilinearExt_add [Fact p.Prime] {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) {f g : S.BB}
    (hf : f ∈ S.semilinearRing) (hg : g ∈ S.semilinearRing) :
    S.semilinearExt e Ps (f + g) = S.semilinearExt e Ps f + S.semilinearExt e Ps g := by
  obtain ⟨m, u, hu⟩ := S.semilinearRing_qform e hf
  obtain ⟨m', v, hv⟩ := S.semilinearRing_qform e hg
  have hsum : C (S.semilinearLam ^ (p ^ e * (m + m'))) * (f + g) = S.semilinearSum (p ^ e)
      (fun i => C (PowerSeries.X ^ (p ^ e * m')) * u i + C (PowerSeries.X ^ (p ^ e * m)) * v i) := by
    calc C (S.semilinearLam ^ (p ^ e * (m + m'))) * (f + g)
        = C (S.semilinearLam ^ (p ^ e * m')) * (C (S.semilinearLam ^ (p ^ e * m)) * f) +
          C (S.semilinearLam ^ (p ^ e * m)) * (C (S.semilinearLam ^ (p ^ e * m')) * g) := by
          rw [show p ^ e * (m + m') = p ^ e * m' + p ^ e * m by ring, pow_add, map_mul]
          ring
      _ = _ := by
          rw [hu, hv, semilinearSum_lam, semilinearSum_lam, ← semilinearSum_add]
          rfl
  rw [semilinearExt_eq hPs hsum, semilinearExt_eq hPs hu, semilinearExt_eq hPs hv]
  have hP : (fun i => Ps (C (PowerSeries.X ^ (p ^ e * m')) * u i +
      C (PowerSeries.X ^ (p ^ e * m)) * v i)) =
      (fun i => C (PowerSeries.X ^ m') * Ps (u i)) + fun i => C (PowerSeries.X ^ m) * Ps (v i) := by
    funext i
    rw [map_add, semilinearExt_Ps_lam hPs, semilinearExt_Ps_lam hPs]
    rfl
  rw [hP, semilinearSum_add, ← semilinearSum_lam, ← semilinearSum_lam]
  have h1 := S.semilinearLam_inv_pow_mul m
  have h2 := S.semilinearLam_inv_pow_mul m'
  rw [pow_add, map_mul]
  linear_combination (C (S.semilinearLam⁻¹ ^ m) * S.semilinearSum 1 (fun i => Ps (u i))) * h2 +
    (C (S.semilinearLam⁻¹ ^ m') * S.semilinearSum 1 (fun i => Ps (v i))) * h1

theorem semilinearExt_zero [Fact p.Prime] {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) : S.semilinearExt e Ps 0 = 0 := by
  rw [semilinearExt_eq hPs (m := 0) (u := 0) (by rw [mul_zero, semilinearSum_zero])]
  simp [semilinearSum]

theorem semilinearExt_sum [Fact p.Prime] {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) {ι : Type*} (s : Finset ι)
    (f : ι → S.BB) (hf : ∀ i ∈ s, f i ∈ S.semilinearRing) :
    S.semilinearExt e Ps (∑ i ∈ s, f i) = ∑ i ∈ s, S.semilinearExt e Ps (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [semilinearExt_zero hPs]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      semilinearExt_add hPs (hf a (Finset.mem_insert_self a s))
        (S.semilinearRing.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem semilinearExt_pow_mul [Fact p.Prime] {e : ℕ} {Ps : S.Lam →+ S.Lam}
    (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) {h f : S.BB}
    (hh : h ∈ S.semilinearRing) (hf : f ∈ S.semilinearRing) :
    S.semilinearExt e Ps (h ^ (p ^ e) * f) = h * S.semilinearExt e Ps f := by
  obtain ⟨m, v, hv⟩ := hh
  obtain ⟨m', u, hu⟩ := S.semilinearRing_qform e hf
  have hq : C (S.semilinearLam ^ (p ^ e * (m + m'))) * (h ^ (p ^ e) * f) =
      S.semilinearSum (p ^ e) (fun l => ∑ i, ∑ j, C (S.semilinearCoeff i j l) ^ (p ^ e) *
        (v i ^ (p ^ e) * u j)) := by
    calc C (S.semilinearLam ^ (p ^ e * (m + m'))) * (h ^ (p ^ e) * f)
        = (C (S.semilinearLam ^ m) * h) ^ (p ^ e) * (C (S.semilinearLam ^ (p ^ e * m')) * f) := by
          rw [show p ^ e * (m + m') = m * p ^ e + p ^ e * m' by ring, pow_add, pow_mul, map_mul,
            map_pow, mul_pow]
          ring
      _ = _ := by
          rw [hv, hu, semilinearSum_frobenius, semilinearSum_mul_pow]
  rw [semilinearExt_eq hPs hq, semilinearExt_eq hPs hu]
  have hP : (fun l => Ps (∑ i, ∑ j, C (S.semilinearCoeff i j l) ^ (p ^ e) *
      (v i ^ (p ^ e) * u j))) =
      fun l => ∑ i, ∑ j, C (S.semilinearCoeff i j l) * (v i * Ps (u j)) := by
    funext l
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_pow, hPs, mul_assoc]
  rw [hP, ← semilinearSum_mul, pow_add, map_mul]
  have h1 := S.semilinearLam_inv_pow_mul m
  have hh' : h = C (S.semilinearLam⁻¹ ^ m) * S.semilinearSum 1 v := by
    rw [← hv, ← mul_assoc, h1, one_mul]
  rw [hh']
  ring

end Setting

end LimitLemma

end LargeCharacteristic

end
