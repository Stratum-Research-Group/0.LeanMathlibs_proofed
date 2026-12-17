import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.OneUnitsWeightedSums
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.TwistedSums.ValuationOfSums
open NNReal Polynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupremumOverUnits

theorem exists_gt_lt_one_lt_pow (s ρ₀ : ℝ≥0) (hs : s < 1) (h0 : ρ₀ < 1) (n : ℕ) :
    ∃ ρ : ℝ≥0, ρ₀ < ρ ∧ ρ < 1 ∧ s < ρ ^ n := by
  obtain ⟨ρ1, h10, h11, h1s⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupremumOverUnits.exists_lt_pow_of_lt_one s hs n
  set y : ℝ≥0 := (ρ₀ + 1) / 2 with hy
  have h0' : (ρ₀ : ℝ) < 1 := by exact_mod_cast h0
  have hy1 : y < 1 := by
    rw [← NNReal.coe_lt_coe, hy]; push_cast; linarith
  have hy0 : ρ₀ < y := by
    rw [← NNReal.coe_lt_coe, hy]; push_cast; linarith
  refine ⟨max ρ1 y, lt_of_lt_of_le hy0 (le_max_right _ _), max_lt h11 hy1, ?_⟩
  exact lt_of_lt_of_le h1s (pow_le_pow_left₀ zero_le (le_max_left _ _) n)

section
variable {K : Type*} [Field K] (w : Valuation K ℝ≥0)

theorem exists_mem_lt_valuation_sum_zpow_mul_of_injOn (S : Set Kˣ) (ρ₀ : ℝ≥0) (hρ₀ : ρ₀ < 1)
    (hval : ∀ ρ : ℝ≥0, ρ₀ < ρ → ρ < 1 → ∃ t ∈ S, w ((t : K) - 1) = ρ) {ι : Type*} (L : Finset ι) (c : ι → K)
    (g : ι → ℤ) (hg : Set.InjOn g (L : Set ι)) (l : ι) (hl : l ∈ L) (r : ℝ≥0) (hr : r < w (c l)) :
    ∃ t ∈ S, w ((t : K) - 1) < 1 ∧ r < w (∑ l' ∈ L, ((t ^ g l' : Kˣ) : K) * c l') := by
  classical
  set m := L.inf' ⟨l, hl⟩ g with hmdef
  let n : ι → ℕ := fun l' => (g l' - m).toNat
  have hn : ∀ l' ∈ L, g l' = m + (n l' : ℤ) := by
    intro l' hl'
    have : m ≤ g l' := Finset.inf'_le g hl'
    simp only [n]
    rw [Int.toNat_of_nonneg (by omega)]; ring
  let Q : K[X] := ∑ l' ∈ L, C (c l') * X ^ n l'
  have hQ : Q.coeff (n l) = c l := by
    simp only [Q]
    rw [finsetSum_coeff, Finset.sum_eq_single l]
    · simp
    · intro l' hl' hne
      rw [coeff_C_mul_X_pow, if_neg]
      intro h
      apply hne
      apply hg hl' hl
      rw [hn l' hl', hn l hl, h]
    · intro h; exact absurd hl h
  let P : K[X] := taylor 1 Q
  have hPQ : taylor (-1) P = Q := by
    simp only [P]; rw [taylor_taylor]; simp
  let s := Finset.range (P.natDegree + 1)
  let Mx : ℝ≥0 := s.sup (fun j => w (P.coeff j))
  have hle : ∀ j, w (P.coeff j) ≤ Mx := by
    intro j
    by_cases hj : j ≤ P.natDegree
    · exact Finset.le_sup (f := fun j => w (P.coeff j)) (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact zero_le
  have hcl : w (c l) ≤ Mx := by
    rw [← hQ, ← hPQ]; exact coeff_taylor_neg_one_le w P Mx hle _
  have hrM : r < Mx := lt_of_lt_of_le hr hcl
  have hM : 0 < Mx := lt_of_le_of_lt zero_le hrM
  have hex : ∃ j, w (P.coeff j) = Mx := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup s Finset.nonempty_range_add_one (fun j => w (P.coeff j))
    exact ⟨j, hj.symm⟩
  set j0 := Nat.find hex with hj0def
  have hj0 : w (P.coeff j0) = Mx := Nat.find_spec hex
  have hmin : ∀ j < j0, w (P.coeff j) < Mx := fun j hj => lt_of_le_of_ne (hle j) (Nat.find_min hex hj)
  set T : ℝ≥0 := max r ((Finset.range j0).sup fun j => w (P.coeff j)) with hTdef
  have hT : T < Mx := by
    apply max_lt hrM
    apply (Finset.sup_lt_iff hM).2
    intro j hj; exact hmin j (Finset.mem_range.1 hj)
  obtain ⟨ρ, hρ0', hρ1, hρ⟩ := exists_gt_lt_one_lt_pow (T / Mx) ρ₀ ((div_lt_one hM).2 hT) hρ₀ j0
  have hρ0 : 0 < ρ := lt_of_le_of_lt zero_le hρ0'
  have hTρ : T < Mx * ρ ^ j0 := by
    have := (div_lt_iff₀ hM).1 hρ; rw [mul_comm]; exact this
  obtain ⟨t, htS, hu⟩ := hval ρ hρ0' hρ1
  set u : K := (t : K) - 1 with hudef
  have htu : (t : K) = u + 1 := by rw [hudef]; ring
  have hu1 : w u < 1 := hu ▸ hρ1
  have ht1 : w (u + 1) = 1 := by
    have := Valuation.map_add_eq_of_lt_left w (x := 1) (y := u) (by simpa using hu1)
    rw [add_comm]; simpa using this
  have ht0 : u + 1 ≠ 0 := by
    intro h; rw [h, map_zero] at ht1; exact zero_ne_one ht1
  refine ⟨t, htS, hu1, ?_⟩
  have hsum : ∑ l' ∈ L, ((t ^ g l' : Kˣ) : K) * c l' = (u + 1) ^ m * Q.eval (u + 1) := by
    simp only [Q]
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' hl' => ?_
    rw [Units.val_zpow_eq_zpow_val, htu, hn l' hl', zpow_add₀ ht0, zpow_natCast]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [hsum, map_mul, map_zpow₀, ht1, one_zpow, one_mul]
  have hQP : Q.eval (u + 1) = P.eval u := by simp only [P]; rw [taylor_eval]
  rw [hQP, eval_eq_sum_range]
  have hj0s : j0 ∈ s := by
    apply Finset.mem_range.2
    have : P.coeff j0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hj0; exact hM.ne' hj0.symm
    have := le_natDegree_of_ne_zero this
    omega
  rw [← Finset.add_sum_erase s _ hj0s]
  have hlead : w (P.coeff j0 * u ^ j0) = Mx * ρ ^ j0 := by rw [map_mul, map_pow, hj0, hu]
  have hpos : 0 < Mx * ρ ^ j0 := mul_pos hM (pow_pos hρ0 _)
  rw [Valuation.map_add_eq_of_lt_left]
  · rw [hlead]; exact lt_of_le_of_lt (le_max_left _ _) hTρ
  · rw [hlead]
    apply Valuation.map_sum_lt w hpos.ne'
    intro j hj
    have hjne := Finset.ne_of_mem_erase hj
    rw [map_mul, map_pow, hu]
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · calc w (P.coeff j) * ρ ^ j ≤ w (P.coeff j) * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hρ1.le)
        _ = w (P.coeff j) := mul_one _
        _ ≤ T := le_trans (Finset.le_sup (f := fun j => w (P.coeff j)) (Finset.mem_range.2 hlt)) (le_max_right _ _)
        _ < Mx * ρ ^ j0 := hTρ
    · calc w (P.coeff j) * ρ ^ j ≤ Mx * ρ ^ j := mul_le_mul' (hle j) le_rfl
        _ < Mx * ρ ^ j0 := mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hgt) hM

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.TwistedSums.ValuationOfSums
