import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.ExpansionMap

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

abbrev semilinearRank : ℕ :=
  Module.finrank (PowerSeries S.k) S.Oint

def semilinearBasis : Module.Basis (Fin S.semilinearRank) (PowerSeries S.k) S.Oint :=
  Module.finBasis (PowerSeries S.k) S.Oint

def semilinearTheta (i : Fin S.semilinearRank) : S.K' :=
  (S.semilinearBasis i : S.K')

def semilinearLam : S.K' :=
  algebraMap (PowerSeries S.k) S.K' PowerSeries.X

def semilinearCoeff (i j l : Fin S.semilinearRank) : PowerSeries S.k :=
  S.semilinearBasis.repr (S.semilinearBasis i * S.semilinearBasis j) l

def semilinearSum (Q : ℕ) (u : Fin S.semilinearRank → S.Lam) : S.BB :=
  ∑ i, C (S.semilinearTheta i ^ Q) * S.io (u i)

theorem semilinearLam_ne_zero : S.semilinearLam ≠ 0 := fun h =>
  PowerSeries.X_ne_zero (S.Oint_algebraMap_injective (h.trans (map_zero _).symm))

theorem semilinear_io_C (r : PowerSeries S.k) :
    S.io (C r) = C (algebraMap (PowerSeries S.k) S.K' r) :=
  S.io_isExpansion.apply_C r

theorem semilinearLaurent_charP : CharP (LaurentSeries S.k) p :=
  charP_of_injective_algebraMap (algebraMap S.k (LaurentSeries S.k)).injective p

theorem semilinearK'_charP : CharP S.K' p := by
  have := S.semilinearLaurent_charP
  exact charP_of_injective_algebraMap (algebraMap (LaurentSeries S.k) S.K').injective p

theorem semilinearBB_charP : CharP S.BB p := by
  have := S.semilinearK'_charP
  exact charP_of_injective_algebraMap (algebraMap S.K' S.BB).injective p

theorem semilinearTheta_decomp (z : S.Oint) :
    (z : S.K') = ∑ l, algebraMap (PowerSeries S.k) S.K' (S.semilinearBasis.repr z l) *
      S.semilinearTheta l := by
  have h := congrArg (fun x : S.Oint => (x : S.K')) (S.semilinearBasis.sum_repr z)
  conv_lhs => rw [← h]
  simp only [semilinearTheta, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def]
  exact Finset.sum_congr rfl fun l _ => rfl

theorem semilinearTheta_decomp_pow [Fact p.Prime] (t : ℕ) (z : S.Oint) :
    (z : S.K') ^ (p ^ t) = ∑ l, (algebraMap (PowerSeries S.k) S.K' (S.semilinearBasis.repr z l))
      ^ (p ^ t) * S.semilinearTheta l ^ (p ^ t) := by
  have := S.semilinearK'_charP
  rw [S.semilinearTheta_decomp z, sum_pow_char_pow]
  simp only [mul_pow]

theorem semilinearTheta_decomp_one (z : S.Oint) :
    (z : S.K') ^ 1 = ∑ l, (algebraMap (PowerSeries S.k) S.K' (S.semilinearBasis.repr z l))
      ^ 1 * S.semilinearTheta l ^ 1 := by
  simpa using S.semilinearTheta_decomp z

theorem semilinearSum_zero (Q : ℕ) : S.semilinearSum Q 0 = 0 := by
  simp [semilinearSum]

theorem semilinearSum_add (Q : ℕ) (u v : Fin S.semilinearRank → S.Lam) :
    S.semilinearSum Q (u + v) = S.semilinearSum Q u + S.semilinearSum Q v := by
  simp [semilinearSum, mul_add, Finset.sum_add_distrib]

theorem semilinearSum_neg (Q : ℕ) (u : Fin S.semilinearRank → S.Lam) :
    S.semilinearSum Q (-u) = -S.semilinearSum Q u := by
  simp [semilinearSum, Finset.sum_neg_distrib]

theorem semilinearSum_sub (Q : ℕ) (u v : Fin S.semilinearRank → S.Lam) :
    S.semilinearSum Q (u - v) = S.semilinearSum Q u - S.semilinearSum Q v := by
  rw [sub_eq_add_neg, semilinearSum_add, semilinearSum_neg, ← sub_eq_add_neg]

theorem semilinearSum_lam (Q m : ℕ) (u : Fin S.semilinearRank → S.Lam) :
    C (S.semilinearLam ^ m) * S.semilinearSum Q u =
      S.semilinearSum Q (fun i => C (PowerSeries.X ^ m) * u i) := by
  simp only [semilinearSum, Finset.mul_sum, map_mul, semilinear_io_C, map_pow, semilinearLam]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem semilinearSum_mul_of (Q : ℕ)
    (hQ : ∀ z : S.Oint, (z : S.K') ^ Q = ∑ l, (algebraMap (PowerSeries S.k) S.K'
      (S.semilinearBasis.repr z l)) ^ Q * S.semilinearTheta l ^ Q)
    (a b : Fin S.semilinearRank → S.Lam) :
    S.semilinearSum Q a * S.semilinearSum Q b =
      S.semilinearSum Q (fun l => ∑ i, ∑ j, C (S.semilinearCoeff i j l) ^ Q * (a i * b j)) := by
  have hθ : ∀ i j, S.semilinearTheta i ^ Q * S.semilinearTheta j ^ Q =
      ∑ l, (algebraMap (PowerSeries S.k) S.K' (S.semilinearCoeff i j l)) ^ Q *
        S.semilinearTheta l ^ Q := by
    intro i j
    rw [← mul_pow]
    exact hQ (S.semilinearBasis i * S.semilinearBasis j)
  unfold semilinearSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (fun x : S.K' => (C x : S.BB)) (hθ i j)
  simp only [map_sum, map_mul, map_pow] at h
  simp only [map_mul, map_pow, semilinear_io_C]
  calc _ = (C (S.semilinearTheta i) ^ Q * C (S.semilinearTheta j) ^ Q) *
        (S.io (a i) * S.io (b j)) := by ring
    _ = _ := by
        rw [h, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring

theorem semilinearSum_mul (a b : Fin S.semilinearRank → S.Lam) :
    S.semilinearSum 1 a * S.semilinearSum 1 b =
      S.semilinearSum 1 (fun l => ∑ i, ∑ j, C (S.semilinearCoeff i j l) * (a i * b j)) := by
  simpa using S.semilinearSum_mul_of 1 S.semilinearTheta_decomp_one a b

theorem semilinearSum_mul_pow [Fact p.Prime] (t : ℕ) (a b : Fin S.semilinearRank → S.Lam) :
    S.semilinearSum (p ^ t) a * S.semilinearSum (p ^ t) b =
      S.semilinearSum (p ^ t)
        (fun l => ∑ i, ∑ j, C (S.semilinearCoeff i j l) ^ (p ^ t) * (a i * b j)) :=
  S.semilinearSum_mul_of (p ^ t) (S.semilinearTheta_decomp_pow t) a b

theorem semilinearSum_frobenius [Fact p.Prime] (e : ℕ) (a : Fin S.semilinearRank → S.Lam) :
    S.semilinearSum 1 a ^ (p ^ e) = S.semilinearSum (p ^ e) (fun i => a i ^ (p ^ e)) := by
  have := S.semilinearBB_charP
  simp only [semilinearSum, sum_pow_char_pow, mul_pow, pow_one, map_pow]

theorem semilinearSum_const (w : S.Oint) :
    (C (w : S.K') : S.BB) = S.semilinearSum 1 (fun l => C (S.semilinearBasis.repr w l)) := by
  rw [S.semilinearTheta_decomp w]
  simp only [semilinearSum, map_sum, map_mul, semilinear_io_C, pow_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem semilinearSum_io_of (Q : ℕ) (hQ : ∀ z : S.Oint, (z : S.K') ^ Q = ∑ l, (algebraMap
      (PowerSeries S.k) S.K' (S.semilinearBasis.repr z l)) ^ Q * S.semilinearTheta l ^ Q)
    (g : S.Lam) :
    S.io g = S.semilinearSum Q (fun l => C (S.semilinearBasis.repr 1 l) ^ Q * g) := by
  have h := congrArg (fun x : S.K' => (C x : S.BB)) (hQ 1)
  simp only [OneMemClass.coe_one, one_pow, map_one, map_sum, map_mul, map_pow] at h
  simp only [semilinearSum, map_mul, map_pow, semilinear_io_C]
  calc S.io g = 1 * S.io g := (one_mul _).symm
    _ = _ := by
      rw [h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring

end Setting

end LimitLemma

end LargeCharacteristic

end
