import Desingularization.SemistableReduction.DerivationLifting.SubstitutionUnderIsometry
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime]

theorem exists_norm_coeff_eq_one_and_coeff_one_ne_zero {q e : PowerSeries P} {γ : P} (hq : CoeffsNormLeOne q) (hq0 : PowerSeries.constantCoeff q = 0)
    (he : CoeffsNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0)
    (hγ0 : γ ≠ 0) (K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) :
    (∃ n, ‖PowerSeries.coeff n e‖ = 1) ∧ PowerSeries.coeff 1 e ≠ 0 := by
  classical
  have hp1 : p ≠ 1 := hp.out.one_lt.ne'
  obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.2 hq0
  have hrc : ∀ n, PowerSeries.coeff n r = PowerSeries.coeff (n + 1) q := fun n => by
    rw [hr, PowerSeries.coeff_succ_X_mul]
  have hri : ∀ n, ‖PowerSeries.coeff n r‖ ≤ 1 := fun n => by rw [hrc]; exact (coeffsNormLeOne_powerSeries_iff q).1 hq _
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have hs : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he0'
  set R := PowerSeries.subst e r with hRdef
  have hR : ∀ n, ‖PowerSeries.coeff n R‖ ≤ 1 := fun n => norm_coeff_subst_le he he0' zero_le_one hri _
  have hR0 : PowerSeries.coeff 0 R = PowerSeries.coeff 1 q := by
    rw [← hrc 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_subst he0' r
  have hu : e * R = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X := by
    rw [← K2, hr, PowerSeries.subst_mul hs, PowerSeries.subst_X hs]
  obtain ⟨e₁, he₁⟩ := PowerSeries.X_dvd_iff.2 he0
  have h1 : PowerSeries.coeff 1 e * PowerSeries.coeff 1 q = -γ := by
    have := congrArg (PowerSeries.coeff 1) hu
    have he1 : PowerSeries.coeff 1 e = PowerSeries.constantCoeff e₁ := by
      rw [he₁, ← zero_add 1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← hR0, he1, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_succ_X_mul, zero_add, ← mul_assoc, ← he₁, this, map_sub, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (Ne.symm hp1)]
    simp
  refine ⟨?_, fun h0 => ?_⟩
  · by_contra hne
    push Not at hne
    have hlt : ∀ n, ‖PowerSeries.coeff n e‖ < 1 := fun n =>
      lt_of_le_of_ne ((coeffsNormLeOne_powerSeries_iff e).1 he n) (hne n)
    have hcp := congrArg (PowerSeries.coeff p) hu
    rw [map_sub, PowerSeries.coeff_X_pow_self, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg hp1, mul_zero, sub_zero,
      PowerSeries.coeff_mul] at hcp
    obtain ⟨x, -, hx⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (⟨(0, p), by simp⟩ : (Finset.HasAntidiagonal.antidiagonal p : Finset (ℕ × ℕ)).Nonempty)
      (fun x : ℕ × ℕ => PowerSeries.coeff x.1 e * PowerSeries.coeff x.2 R)
    rw [hcp, norm_one, norm_mul] at hx
    have := mul_le_mul_of_nonneg_left (hR x.2) (norm_nonneg (PowerSeries.coeff x.1 e))
    linarith [hlt x.1]
  · rw [h0, zero_mul] at h1
    exact hγ0 (neg_eq_zero.1 h1.symm)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem exists_subst_eq_of_artinSchreier_solution {π c β ρ γ κ : P} {H g q e y : PowerSeries P} {B : ℝ}
    (hπ : π ≠ 0) (hc : c * π ^ p = 1) (hρ0 : ρ ≠ 0) (hρ : ρ ^ p = β) (hγ : γ * β = ρ)
    (hγ1 : ‖γ‖ < 1) (hB : 0 ≤ B) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (hq : CoeffsNormLeOne q)
    (hq0 : PowerSeries.constantCoeff q = 0) (hq1 : ‖PowerSeries.coeff 1 q‖ = 1)
    (he0 : PowerSeries.constantCoeff e = 0)
    (K1 : PowerSeries.C c * H = PowerSeries.C (κ ^ p - κ) + (g ^ p - g) + PowerSeries.C β * q)
    (K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)
    (K3 : y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C κ + PowerSeries.C ρ * PowerSeries.X))
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q) (hi : Desingularization.SemistableReduction.UniversalPolydiscs.IsIsometric i) (σ : Type) [Fintype σ]
    (x f : MvPowerSeries σ Q) (hx : CoeffsNormLeOne x) (hx0 : MvPowerSeries.constantCoeff x = i (PowerSeries.constantCoeff y))
    (hf : CoeffsNormLeOne f) (hf0 : MvPowerSeries.constantCoeff f = 0)
    (hxeq : x ^ p - MvPowerSeries.C (i π ^ (p - 1)) * x = PowerSeries.subst f (PowerSeries.map i H)) :
    ∃ θ : MvPowerSeries σ Q, CoeffsNormLeOne θ ∧ MvPowerSeries.constantCoeff θ = 0 ∧
      PowerSeries.subst θ (PowerSeries.map i e) = f ∧ PowerSeries.subst θ (PowerSeries.map i y) = x := by
  haveI : CharP Q p := charP_of_injective_ringHom i.injective p
  haveI : CharP (MvPowerSeries σ Q) p := charP_mvPowerSeries p
  have hβ0 : β ≠ 0 := by rintro rfl; rw [mul_zero] at hγ; exact hρ0 hγ.symm
  have hsf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf0
  have hu : IsUnit (PowerSeries.coeff 1 q) := by
    refine Ne.isUnit fun h0 => ?_; rw [h0, norm_zero] at hq1; exact zero_ne_one hq1
  set L := PowerSeries.substInvOfIsUnit q hu with hL
  have hLq : PowerSeries.subst q L = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left q hq0 hu
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have hse : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he0'
  have hsq : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq0
  have heL : e = PowerSeries.subst (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) L := by
    rw [← K2, ← PowerSeries.subst_comp_subst_apply hsq hse, hLq, PowerSeries.subst_X hse]
  set Tg := PowerSeries.subst f (PowerSeries.map i g) with hTg
  set Tq := PowerSeries.subst f (PowerSeries.map i q) with hTq
  set TH := PowerSeries.subst f (PowerSeries.map i H) with hTH
  have hK1 : MvPowerSeries.C (i c) * TH = MvPowerSeries.C (i κ) ^ p - MvPowerSeries.C (i κ) + (Tg ^ p - Tg) +
      MvPowerSeries.C (i β) * Tq := by
    have h := congrArg (fun F => PowerSeries.subst f (PowerSeries.map i F)) K1
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.map_C, PowerSeries.subst_add hsf,
      PowerSeries.subst_sub hsf, PowerSeries.subst_mul hsf, PowerSeries.subst_pow hsf, subst_C] at h
    rw [← hTg, ← hTq, ← hTH] at h
    exact h
  have hxe : x ^ p - MvPowerSeries.C (i π) ^ (p - 1) * x = TH := by rw [← map_pow]; exact hxeq
  set A := MvPowerSeries.C (σ := σ) (i π)⁻¹ with hA
  set w := A * x - Tg - MvPowerSeries.C (i κ) with hw
  set θ := MvPowerSeries.C (σ := σ) (i ρ)⁻¹ * w with hθ
  have hiπ : i π ≠ 0 := (map_ne_zero i).2 hπ
  have hiρ : i ρ ≠ 0 := (map_ne_zero i).2 hρ0
  have hiβ : i β ≠ 0 := (map_ne_zero i).2 hβ0
  have s1 : MvPowerSeries.C (σ := σ) (i c) * MvPowerSeries.C (i π) ^ (p - 1) = A := by
    rw [← map_pow, ← map_mul, hA]; congr 1
    have : i c * i π ^ p = 1 := by rw [← map_pow, ← map_mul, hc, map_one]
    have hp1 : p = p - 1 + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
    rw [hp1, pow_succ] at this
    field_simp
    linear_combination this
  have s2 : A ^ p = MvPowerSeries.C (σ := σ) (i c) := by
    rw [hA, ← map_pow]; congr 1
    have : i c * i π ^ p = 1 := by rw [← map_pow, ← map_mul, hc, map_one]
    rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left this).symm
  have hwp : w ^ p - w = MvPowerSeries.C (i β) * Tq := by
    have hfr : w ^ p = A ^ p * x ^ p - Tg ^ p - MvPowerSeries.C (i κ) ^ p := by
      rw [hw, sub_pow_char, sub_pow_char, mul_pow]
    rw [hfr, s2]
    linear_combination MvPowerSeries.C (σ := σ) (i c) * hxe + hK1 + x * s1
  have s3 : MvPowerSeries.C (σ := σ) (i ρ)⁻¹ ^ p = MvPowerSeries.C (i β)⁻¹ := by
    rw [← map_pow, inv_pow, ← map_pow, hρ]
  have s4 : MvPowerSeries.C (σ := σ) (i γ) * MvPowerSeries.C (i ρ)⁻¹ = MvPowerSeries.C (i β)⁻¹ := by
    rw [← map_mul]; congr 1
    have : i γ * i β = i ρ := by rw [← map_mul, hγ]
    field_simp; linear_combination this
  have s5 : MvPowerSeries.C (σ := σ) (i β)⁻¹ * MvPowerSeries.C (i β) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hiβ, map_one]
  have hθeq : θ ^ p - MvPowerSeries.C (i γ) * θ = Tq := by
    rw [hθ, mul_pow]
    linear_combination w ^ p * s3 - w * s4 + MvPowerSeries.C (σ := σ) (i β)⁻¹ * hwp + Tq * s5
  have hTgB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs Tg := ⟨B, norm_coeff_subst_le hf hf0 hB (norm_coeff_map_le_of_isIsometric hi hg)⟩
  have hTqI : CoeffsNormLeOne Tq := norm_coeff_subst_le hf hf0 zero_le_one (norm_coeff_map_le_of_isIsometric hi ((coeffsNormLeOne_powerSeries_iff q).1 hq))
  have hθB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs θ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) ⟨1, hx⟩) hTgB) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))
  have hθI : CoeffsNormLeOne θ := coeffsNormLeOne_of_artinSchreier_of_bounded p hθB (c := i γ) (by rw [hi]; exact hγ1) (by rw [hθeq]; exact hTqI)
  have hg0 : PowerSeries.constantCoeff (PowerSeries.subst e g) = PowerSeries.constantCoeff g := constantCoeff_subst he0' g
  have hy0 : PowerSeries.constantCoeff y = π * (PowerSeries.constantCoeff g + κ) := by
    rw [K3, map_mul, map_add, map_add, map_mul, hg0, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, add_zero]
  have hTg0 : MvPowerSeries.constantCoeff Tg = i (PowerSeries.constantCoeff g) := by
    rw [hTg, constantCoeff_subst hf0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hθ0 : MvPowerSeries.constantCoeff θ = 0 := by
    rw [hθ, hw, hA]
    simp only [map_mul, map_sub, MvPowerSeries.constantCoeff_C, hx0, hTg0, hy0, map_add]
    field_simp
    ring
  have hsθ : PowerSeries.HasSubst θ := PowerSeries.HasSubst.of_constantCoeff_zero hθ0
  have hsU : PowerSeries.HasSubst (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X : PowerSeries P) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hp.out.ne_zero])
  have hsU' : PowerSeries.HasSubst
      (PowerSeries.map i (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X : PowerSeries P)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hp.out.ne_zero])
  have hsq' : PowerSeries.HasSubst (PowerSeries.map i q) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0, map_zero])
  have hU : PowerSeries.subst θ (PowerSeries.map i (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)) =
      θ ^ p - MvPowerSeries.C (i γ) * θ := by
    rw [map_sub, map_pow, map_mul, PowerSeries.map_X, PowerSeries.map_C, PowerSeries.subst_sub hsθ,
      PowerSeries.subst_pow hsθ, subst_C_mul hθ0, PowerSeries.subst_X hsθ]
  have hmapL : PowerSeries.subst (PowerSeries.map i q) (PowerSeries.map i L) = PowerSeries.X := by
    rw [← map_subst hsq, hLq, PowerSeries.map_X]
  have hE : PowerSeries.subst θ (PowerSeries.map i e) = f := by
    rw [heL, map_subst hsU, PowerSeries.subst_comp_subst_apply hsU' hsθ, hU, hθeq, hTq,
      ← PowerSeries.subst_comp_subst_apply hsq' hsf, hmapL, PowerSeries.subst_X hsf]
  refine ⟨θ, hθI, hθ0, hE, ?_⟩
  have hse' : PowerSeries.HasSubst (PowerSeries.map i e) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, he0, map_zero])
  have hmy : PowerSeries.map i y = PowerSeries.C (i π) * (PowerSeries.subst (PowerSeries.map i e)
      (PowerSeries.map i g) + PowerSeries.C (i κ) + PowerSeries.C (i ρ) * PowerSeries.X) := by
    rw [K3, map_mul, map_add, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C,
      PowerSeries.map_X, map_subst hse]
  have s6 : MvPowerSeries.C (σ := σ) (i ρ) * MvPowerSeries.C (i ρ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hiρ, map_one]
  have s7 : MvPowerSeries.C (σ := σ) (i π) * A = 1 := by
    rw [hA, ← map_mul, mul_inv_cancel₀ hiπ, map_one]
  rw [hmy, subst_C_mul hθ0, PowerSeries.subst_add hsθ, PowerSeries.subst_add hsθ, subst_C, subst_C_mul hθ0,
    PowerSeries.subst_X hsθ, PowerSeries.subst_comp_subst_apply hse' hsθ, hE, ← hTg, hθ]
  linear_combination MvPowerSeries.C (σ := σ) (i π) * w * s6 + x * s7

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
