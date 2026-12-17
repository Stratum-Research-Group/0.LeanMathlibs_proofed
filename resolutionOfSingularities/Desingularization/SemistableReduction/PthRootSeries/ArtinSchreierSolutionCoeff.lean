import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowerSeriesModels
import Desingularization.CompleteValuedFields.EvalTsum
open PowerSeries
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  obtain ⟨x, hx⟩ := h (Set.range fun n => (u n, (1 / 2 : ℝ) ^ n)) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max n m), (hu n _ _ (le_max_left _ _) le_rfl).le,
      (hu m _ _ (le_max_right _ _) le_rfl).le⟩)
  refine ⟨x, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)))⟩
  exact Metric.mem_closedBall'.1 (Set.mem_iInter₂.1 hx _ ⟨n, rfl⟩)

section
variable {P : Type u} [Field P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem charP_powerSeries : CharP (PowerSeries P) p :=
  charP_of_injective_algebraMap (algebraMap P (PowerSeries P)).injective p

theorem add_pow_char (f g : PowerSeries P) : (f + g) ^ p = f ^ p + g ^ p := by
  have := charP_powerSeries (P := P) p; exact _root_.add_pow_char f g p

theorem sub_pow_char (f g : PowerSeries P) : (f - g) ^ p = f ^ p - g ^ p := by
  have := charP_powerSeries (P := P) p; exact _root_.sub_pow_char f g

theorem coeff_pow_char (n : ℕ) : ∀ f : PowerSeries P,
    coeff n (f ^ p) = if p ∣ n then coeff (n / p) f ^ p else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f
  have hp1 := hp.out.one_lt
  set f₁ : PowerSeries P := mk fun i => coeff (i + 1) f
  have hf : f = f₁ * X + C (constantCoeff f) := eq_shift_mul_X_add_const f
  have h2 : f ^ p = f₁ ^ p * X ^ p + C (constantCoeff f ^ p) := by
    conv_lhs => rw [hf]
    rw [add_pow_char p, mul_pow, map_pow]
  rw [h2, map_add, coeff_mul_X_pow', coeff_C]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp.out.ne_zero]
  · rw [if_neg hn.ne', add_zero]
    by_cases hpn : p ≤ n
    · rw [if_pos hpn, ih (n - p) (by omega) f₁]
      have hd : p ∣ n - p ↔ p ∣ n := by
        constructor
        · intro h; have := Nat.dvd_add h (dvd_refl p); rwa [Nat.sub_add_cancel hpn] at this
        · intro h; exact Nat.dvd_sub h (dvd_refl p)
      by_cases h : p ∣ n
      · rw [if_pos (hd.2 h), if_pos h]
        obtain ⟨q, rfl⟩ := h
        have hq : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · simp at hn
          · exact hq
        have e1 : (p * q - p) / p = q - 1 := by
          rw [show p * q - p = p * (q - 1) by rw [Nat.mul_sub, mul_one]]
          exact Nat.mul_div_cancel_left _ (by omega)
        rw [e1, Nat.mul_div_cancel_left _ (by omega)]
        simp only [f₁, coeff_mk, Nat.sub_add_cancel hq]
      · rw [if_neg (fun h' => h (hd.1 h')), if_neg h]
    · rw [if_neg hpn]
      have : ¬ p ∣ n := fun h => hpn (Nat.le_of_dvd hn h)
      rw [if_neg this]

noncomputable def artinSchreierSolutionCoeff (K : ℕ → P) (z0 : P) : ℕ → P
  | 0 => z0
  | n + 1 => (if _h : 1 < p ∧ p ∣ n + 1 then artinSchreierSolutionCoeff K z0 ((n + 1) / p) ^ p else 0) - K (n + 1)
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) _h.1

theorem artinSchreierSolutionCoeff_zero (K : ℕ → P) (z0 : P) : artinSchreierSolutionCoeff p K z0 0 = z0 := by rw [artinSchreierSolutionCoeff]

theorem artinSchreierSolutionCoeff_of_pos (K : ℕ → P) (z0 : P) {n : ℕ} (hn : 0 < n) :
    artinSchreierSolutionCoeff p K z0 n = (if p ∣ n then artinSchreierSolutionCoeff p K z0 (n / p) ^ p else 0) - K n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [artinSchreierSolutionCoeff]
  simp only [hp.out.one_lt, true_and, dite_eq_ite]

theorem mk_artinSchreierSolutionCoeff_pow_sub_self (K : ℕ → P) (z0 : P) (h0 : z0 ^ p - z0 = K 0) :
    (mk (artinSchreierSolutionCoeff p K z0)) ^ p - mk (artinSchreierSolutionCoeff p K z0) = mk K := by
  ext n
  rw [map_sub, coeff_pow_char p, coeff_mk, coeff_mk, coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [artinSchreierSolutionCoeff_zero, h0]
  · rw [artinSchreierSolutionCoeff_of_pos p K z0 hn]
    split_ifs <;> ring

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc
