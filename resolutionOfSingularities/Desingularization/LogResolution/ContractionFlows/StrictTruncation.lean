import Desingularization.LogResolution.ContractionFlows.WeightedDeterminantBound
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def truncLt (d : ℕ) (f : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun n => if n < d then PowerSeries.coeff n f else 0

lemma coeff_truncLt (d n : ℕ) (f : PowerSeries P) :
    PowerSeries.coeff n (truncLt d f) = if n < d then PowerSeries.coeff n f else 0 :=
  PowerSeries.coeff_mk _ _

lemma coeff_firstOrderRemainder_eq_of_coeffVanishBelow {d : ℕ} (hd : 1 ≤ d) {V W W' : σ → PowerSeries P} (hV0 : ConstantCoeffsZero V) (hW0 : ConstantCoeffsZero W)
    (hW'0 : ConstantCoeffsZero W') (hdiff : ∀ l, CoeffVanishBelow d (W l - W' l)) (G : MvPowerSeries σ P) :
    ∀ j, j ≤ d → PowerSeries.coeff j (firstOrderRemainder V W G) = PowerSeries.coeff j (firstOrderRemainder V W' G) := by
  set Z : σ → PowerSeries P := W - W' with hZdef
  have hZ0 : ConstantCoeffsZero Z := fun l => by simp [hZdef, hW0 l, hW'0 l]
  have hX0 : ConstantCoeffsZero (V + W') := hV0.add hW'0
  have hXZ : V + W' + Z = V + W := by funext l; simp [hZdef]
  have e : firstOrderRemainder V W G - firstOrderRemainder V W' G = (subst (V + W' + Z) G - subst (V + W') G) - linearTerm V Z G := by
    rw [hXZ, hZdef, ← linearTerm_sub_linearTerm]; simp only [firstOrderRemainder]; ring
  have h1 := coeffVanishBelow_subst_add_sub_and_coeff_eq_sum hd hX0 hZ0 hdiff G
  have h2 := coeff_linearTerm_of_le (Z := Z) hV0 (fun l => by simpa [hZdef] using hdiff l) G
  intro j hj
  have : PowerSeries.coeff j (firstOrderRemainder V W G - firstOrderRemainder V W' G) = 0 := by
    rw [e, map_sub]
    rcases lt_or_eq_of_le hj with h | h
    · rw [h1.1 j h, h2 j hj, if_neg h.ne, sub_zero]
    · subst h; rw [h1.2, h2 j le_rfl, if_pos rfl, sub_self]
  rwa [map_sub, sub_eq_zero] at this

lemma weightedCoeffBounded_of_eq_neg_sum_mul_remainder {r δ ε Mi C : ℝ} (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hMi : 0 ≤ Mi) (hC : 0 ≤ C) (hδe : Mi * ε = δ) (hq : C * δ ^ 2 ≤ ε)
    {β : σ → MvPowerSeries σ P} (hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C)
    {V W E : σ → PowerSeries P} {B : σ → σ → PowerSeries P} (hV0 : ConstantCoeffsZero V) (hW0 : ConstantCoeffsZero W)
    (hV : ∀ l, WeightedCoeffBounded r (V l) 1) (hE : ∀ l, WeightedCoeffBounded r (E l) ε) (hB : ∀ m l, WeightedCoeffBounded r (B m l) Mi)
    (hW : ∀ m, W m = -∑ l, B m l * (E l + firstOrderRemainder V W (β l))) : ∀ m, WeightedCoeffBounded r (W m) δ := by
  suffices H : ∀ d, ∀ m, ∀ n, n ≤ d → ‖PowerSeries.coeff n (W m)‖ * r ^ n ≤ δ from
    fun m n => H n m n le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; intro m n hn
      rw [Nat.le_zero.1 hn]
      have : PowerSeries.coeff 0 (W m) = 0 := by simpa using hW0 m
      rw [this, norm_zero, zero_mul]; exact hδ0
    · set W' : σ → PowerSeries P := fun l => truncLt d (W l) with hW'def
      have hW'b : ∀ l, WeightedCoeffBounded r (W' l) δ := fun l n => by
        rw [hW'def, coeff_truncLt]; split_ifs with h
        · exact ih n h l n le_rfl
        · simpa using hδ0
      have hW'0 : ConstantCoeffsZero W' := fun l => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hW'def]
        simp only
        rw [coeff_truncLt, if_pos hd, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hW0 l
      have hdiff : ∀ l, CoeffVanishBelow d (W l - W' l) := fun l n hn => by
        rw [map_sub, hW'def, coeff_truncLt, if_pos hn, sub_self]
      have hT' : ∀ l, WeightedCoeffBounded r (firstOrderRemainder V W' (β l)) (C * δ ^ 2) := fun l =>
        weightedCoeffBounded_firstOrderRemainder hr hδ0 hδ1 hC hV0 hW'0 hV hW'b (hβ l)
      have hET : ∀ l, WeightedCoeffBoundedUpTo r d (E l + firstOrderRemainder V W (β l)) ε := fun l j hj => by
        rw [map_add, coeff_firstOrderRemainder_eq_of_coeffVanishBelow hd hV0 hW0 hW'0 hdiff (β l) j hj, ← map_add]
        exact weightedCoeffBounded_add (hE l) ((hT' l).mono hq) hr.le j
      intro m n hn
      rw [hW m, ← hδe]
      exact weightedCoeffBoundedUpTo_neg (weightedCoeffBoundedUpTo_sum _ hr.le (mul_nonneg hMi hε) _ fun l _ =>
        weightedCoeffBoundedUpTo_mul hr hMi hε (hB m l) (hET l)) n hn

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
