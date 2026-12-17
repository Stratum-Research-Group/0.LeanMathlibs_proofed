import Desingularization.SemistableReduction.DerivationLifting.TaylorExpansionAt
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {R : Type u} [CommRing R]

theorem constantCoeff_subst {a : MvPowerSeries σ R} (ha : MvPowerSeries.constantCoeff a = 0) (f : PowerSeries R) :
    MvPowerSeries.constantCoeff (PowerSeries.subst a f) = PowerSeries.constantCoeff f := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hf : f = PowerSeries.C (PowerSeries.constantCoeff f) + (f - PowerSeries.C (PowerSeries.constantCoeff f)) := by ring
  conv_lhs => rw [hf]
  rw [PowerSeries.subst_add hs, PowerSeries.subst_C, map_add, MvPowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_subst_eq_zero ha _ (by simp), add_zero]

theorem subst_C {a : MvPowerSeries σ R} (r : R) :
    PowerSeries.subst a (PowerSeries.C r) = MvPowerSeries.C r := PowerSeries.subst_C r

theorem subst_C_mul {a : MvPowerSeries σ R} (ha : MvPowerSeries.constantCoeff a = 0) (r : R)
    (f : PowerSeries R) :
    PowerSeries.subst a (PowerSeries.C r * f) = MvPowerSeries.C r * PowerSeries.subst a f := by
  rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero ha), subst_C]

theorem map_subst {S : Type u} [CommRing S] {a : PowerSeries R} (ha : PowerSeries.HasSubst a) (h : R →+* S)
    (f : PowerSeries R) :
    PowerSeries.map h (PowerSeries.subst a f) = PowerSeries.subst (PowerSeries.map h a) (PowerSeries.map h f) :=
  PowerSeries.map_subst ha f

end

section
variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist P] [IsUltrametricDist Q]

theorem norm_coeff_map_le_of_isIsometric {i : P →+* Q} (hi : Desingularization.SemistableReduction.UniversalPolydiscs.IsIsometric i) {f : PowerSeries P} {B : ℝ}
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : ∀ n, ‖PowerSeries.coeff n (PowerSeries.map i f)‖ ≤ B := by
  intro n
  rw [PowerSeries.coeff_map, hi]
  exact hf n

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem coeffsNormLeOne_sum_C_mul_X_pow (a : ℕ → P) (ha : ∀ i, ‖a i‖ ≤ 1) (N : ℕ) :
    CoeffsNormLeOne (∑ i : Fin N, PowerSeries.C (a i.1) * PowerSeries.X ^ i.1 : PowerSeries P) := by
  classical
  rw [coeffsNormLeOne_powerSeries_iff]
  intro k
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [PowerSeries.coeff_C_mul_X_pow]
  split_ifs
  · exact ha _
  · simp

theorem coeffsNormLeOne_substInvOfIsUnit {q : PowerSeries P} (hq : CoeffsNormLeOne q)
    (hu : IsUnit (PowerSeries.coeff 1 q)) (hq1 : ‖PowerSeries.coeff 1 q‖ = 1) :
    CoeffsNormLeOne (PowerSeries.substInvOfIsUnit q hu) := by
  let _ := hu.invertible
  rw [PowerSeries.substInvOfIsUnit_eq_substInv, coeffsNormLeOne_powerSeries_iff]
  have hinv : ‖⅟(PowerSeries.coeff 1 q)‖ = 1 := by rw [invOf_eq_inv, norm_inv, hq1, inv_one]
  have key : ∀ n, ‖PowerSeries.substInvFun q n‖ ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    match n, ih with
    | 0, _ => simp [PowerSeries.substInvFun]
    | 1, _ => simp [PowerSeries.substInvFun, hq1]
    | n + 2, ih =>
      rw [PowerSeries.substInvFun]
      swap
      · omega
      rw [norm_mul, norm_neg, hinv, one_mul]
      have hB := coeffsNormLeOne_sum_C_mul_X_pow (fun i => if i < n + 2 then PowerSeries.substInvFun q i else 0)
        (fun i => by split_ifs with h; exacts [ih i h, by simp]) (n + 1 + 1)
      have heq : (∑ i : Fin (n + 1 + 1), PowerSeries.C (PowerSeries.substInvFun q i.1) * PowerSeries.X ^ i.1 : PowerSeries P) =
          ∑ i : Fin (n + 1 + 1), PowerSeries.C ((fun i => if i < n + 2 then PowerSeries.substInvFun q i else 0) i.1) *
            PowerSeries.X ^ i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [if_pos i.2]
      have hB0 : MvPowerSeries.constantCoeff
          (∑ i : Fin (n + 1 + 1), PowerSeries.C (PowerSeries.substInvFun q i.1) * PowerSeries.X ^ i.1 : PowerSeries P) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases Nat.eq_zero_or_pos i.1 with h | h
        · rw [h]; simp [PowerSeries.substInvFun]
        · rw [map_mul, map_pow, show MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries P) = 0 from
            PowerSeries.constantCoeff_X, zero_pow h.ne', mul_zero]
      rw [← heq] at hB
      have := norm_coeff_subst_le hB hB0 zero_le_one ((coeffsNormLeOne_powerSeries_iff q).1 hq) (Finsupp.single () (n + 1 + 1))
      exact this
  intro n
  rw [PowerSeries.substInv, PowerSeries.coeff_mk]
  exact key n

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
