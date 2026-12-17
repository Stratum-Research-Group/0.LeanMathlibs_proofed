import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.MatrixNormBounds
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def truncLinear (d : ℕ) (f : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun n => if n < d then PowerSeries.coeff n f else 0

lemma coeff_truncLinear (d n : ℕ) (f : PowerSeries P) :
    PowerSeries.coeff n (truncLinear d f) = if n < d then PowerSeries.coeff n f else 0 :=
  PowerSeries.coeff_mk _ _

lemma exists_zero_of_newton_local {d : ℕ} (hd : 1 ≤ d) {V W W' : σ → PowerSeries P} (hV0 : zeroSet V) (hW0 : zeroSet W)
    (hW'0 : zeroSet W') (hdiff : ∀ l, order d (W l - W' l)) (G : MvPowerSeries σ P) :
    ∀ j, j ≤ d → PowerSeries.coeff j (taylorExpansion V W G) = PowerSeries.coeff j (taylorExpansion V W' G) := by
  set Z : σ → PowerSeries P := W - W' with hZdef
  have hZ0 : zeroSet Z := fun l => by simp [hZdef, hW0 l, hW'0 l]
  have hX0 : zeroSet (V + W') := hV0.add hW'0
  have hXZ : V + W' + Z = V + W := by funext l; simp [hZdef]
  have e : taylorExpansion V W G - taylorExpansion V W' G = (subst (V + W' + Z) G - subst (V + W') G) - linearPart V Z G := by
    rw [hXZ, hZdef, ← linearPart_sub]; simp only [taylorExpansion]; ring
  have h1 := first_order_approximation hd hX0 hZ0 hdiff G
  have h2 := linearPart_local (Z := Z) hV0 (fun l => by simpa [hZdef] using hdiff l) G
  intro j hj
  have key : PowerSeries.coeff j (taylorExpansion V W G - taylorExpansion V W' G) = 0 := by
    rw [e, map_sub]
    rcases lt_or_eq_of_le hj with h | h
    · rw [h1.1 j h, h2 j hj, if_neg h.ne, sub_zero]
    · subst h; rw [h1.2, h2 j le_rfl, if_pos rfl, sub_self]
  rwa [map_sub, sub_eq_zero] at key

lemma exists_zero_of_newton {r δ ε Mi C : ℝ} (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hMi : 0 ≤ Mi) (hC : 0 ≤ C) (hδe : Mi * ε = δ) (hq : C * δ ^ 2 ≤ ε)
    {β : σ → MvPowerSeries σ P} (hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C)
    {V W E : σ → PowerSeries P} {B : σ → σ → PowerSeries P} (hV0 : zeroSet V) (hW0 : zeroSet W)
    (hV : ∀ l, bound r (V l) 1) (hE : ∀ l, bound r (E l) ε) (hB : ∀ m l, bound r (B m l) Mi)
    (hW : ∀ m, W m = -∑ l, B m l * (E l + taylorExpansion V W (β l))) : ∀ m, bound r (W m) δ := by
  suffices H : ∀ d, ∀ m, ∀ n, n ≤ d → ‖PowerSeries.coeff n (W m)‖ * r ^ n ≤ δ from
    fun m n => H n m n le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; intro m n hn
      rw [Nat.le_zero.1 hn]
      have h0 : PowerSeries.coeff 0 (W m) = 0 := by simpa using hW0 m
      rw [h0, norm_zero, zero_mul]; exact hδ0
    · set W' : σ → PowerSeries P := fun l => truncLinear d (W l) with hW'def
      have hW'b : ∀ l, bound r (W' l) δ := fun l n => by
        rw [hW'def, coeff_truncLinear]; split_ifs with h
        · exact ih n h l n le_rfl
        · simpa using hδ0
      have hW'0 : zeroSet W' := fun l => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hW'def]
        simp only
        rw [coeff_truncLinear, if_pos hd, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hW0 l
      have hdiff : ∀ l, order d (W l - W' l) := fun l n hn => by
        rw [map_sub, hW'def, coeff_truncLinear, if_pos hn, sub_self]
      have hT' : ∀ l, bound r (taylorExpansion V W' (β l)) (C * δ ^ 2) := fun l =>
        norm_taylor_le hr hδ0 hδ1 hC hV0 hW'0 hV hW'b (hβ l)
      have hET : ∀ l, IsBoundedBy r d (E l + taylorExpansion V W (β l)) ε := fun l j hj => by
        rw [map_add, exists_zero_of_newton_local hd hV0 hW0 hW'0 hdiff (β l) j hj, ← map_add]
        exact bound_add (hE l) ((hT' l).mono hq) hr.le j
      intro m n hn
      rw [hW m, ← hδe]
      exact isBoundedBy_neg (isBoundedBy_sum _ hr.le (mul_nonneg hMi hε) _ fun l _ =>
        isBoundedBy_mul hr hMi hε (hB m l) (hET l)) n hn

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
