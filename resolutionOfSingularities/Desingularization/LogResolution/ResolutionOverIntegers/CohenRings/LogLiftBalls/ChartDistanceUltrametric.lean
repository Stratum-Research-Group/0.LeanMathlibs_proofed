import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ChartDistanceUltrametric

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def coordinateNormAtCenter (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (τ₀ : Fin n → O) (i : Fin n) : ℝ≥0 :=
  if i ∈ C.xs then V.v (τ₀ i) else 1

theorem untiltNorm_neg (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  have h1 := (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 (-1) isUnit_one.neg
  rw [neg_eq_neg_one_mul, (hN ξ hξ).2.1, h1, one_mul]

theorem untiltNorm_sub_le_max (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (a b : WittVector p O) :
    untiltNorm V ξ (a - b) ≤ max (untiltNorm V ξ a) (untiltNorm V ξ b) := by
  have := (hN ξ hξ).2.2.1 a (-b)
  rwa [untiltNorm_neg V hN hξ, ← sub_eq_add_neg] at this

theorem untiltNorm_sub_comm (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (a b : WittVector p O) :
    untiltNorm V ξ (a - b) = untiltNorm V ξ (b - a) := by
  rw [← neg_sub, untiltNorm_neg V hN hξ]

theorem untiltNorm_eq_of_untiltNorm_sub_lt (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (a b : WittVector p O)
    (h : untiltNorm V ξ (a - b) < untiltNorm V ξ b) : untiltNorm V ξ a = untiltNorm V ξ b := by
  have hadd := (hN ξ hξ).2.2.1
  have h1 : untiltNorm V ξ a ≤ untiltNorm V ξ b := by
    have := hadd (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  have h2 : untiltNorm V ξ b ≤ max (untiltNorm V ξ (a - b)) (untiltNorm V ξ a) := by
    have := hadd (-(a - b)) a
    rw [untiltNorm_neg V hN hξ] at this
    rwa [neg_sub, sub_add_cancel] at this
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h (not_lt.2 h3)
  · exact le_antisymm h1 h3

theorem untiltNorm_logFactor_eq_coordinateNormAtCenter (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {C : StrictLogChart p n S}
    {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : IsLift V C j τ₀) (i : Fin n) :
    untiltNorm V ξ (j (C.logFactor i)) = coordinateNormAtCenter V C τ₀ i := by
  unfold StrictLogChart.logFactor coordinateNormAtCenter
  split_ifs with hi
  · obtain ⟨w, hw, he⟩ := hj.1 i hi
    rw [he, (hN ξ hξ).2.1, (hN ξ hξ).1, (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
  · rw [map_one]
    exact (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem valuation_prod_pow_exponent_le_coordinateNormAtCenter (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (τ₀ : Fin n → O) (i : Fin n) :
    V.v (∏ k, τ₀ k ^ C.α k) ≤ coordinateNormAtCenter V C τ₀ i := by
  unfold coordinateNormAtCenter
  split_ifs with hi
  · rw [map_prod]
    calc ∏ k, V.v (τ₀ k ^ C.α k) ≤ V.v (τ₀ i ^ C.α i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          apply mul_le_of_le_one_right (by positivity)
          apply Finset.prod_le_one₀ (fun _ _ => by positivity)
          intro k _
          rw [map_pow]
          exact pow_le_one₀ (by positivity) (V.le_one _)
      _ ≤ V.v (τ₀ i) := by
          rw [map_pow]
          exact pow_le_of_le_one (by positivity) (V.le_one _) (by have := C.α_pos i hi; omega)
  · exact V.le_one _

theorem coordinateNormAtCenter_pos (V : PerfectCompleteValuation p O) {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : IsLift V C j τ₀) (i : Fin n) : 0 < coordinateNormAtCenter V C τ₀ i := by
  unfold coordinateNormAtCenter
  split_ifs with hi
  · rw [pos_iff_ne_zero]
    intro h0
    apply hj.2.1
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [V.eq_zero _ h0]
    exact zero_pow (by have := C.α_pos i hi; omega)
  · exact one_pos

theorem chartDistance_eq_sup (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {C : StrictLogChart p n S}
    {j j' : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hy' : IsDistinguished V (j' (C.definingEquation p))) (hj : IsLift V C j τ₀) :
    chartDistance V C j j' = Finset.univ.sup fun i =>
      untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) / coordinateNormAtCenter V C τ₀ i := by
  unfold chartDistance
  exact Finset.sup_congr rfl fun i _ => by rw [untiltNorm_logFactor_eq_coordinateNormAtCenter V hN hy' hj i]

theorem untiltNorm_coord_sub_le_chartDistance_mul (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {C : StrictLogChart p n S}
    {j j' : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hy' : IsDistinguished V (j' (C.definingEquation p))) (hj : IsLift V C j τ₀) (i : Fin n) :
    untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) ≤ chartDistance V C j j' * coordinateNormAtCenter V C τ₀ i := by
  rw [← div_le_iff₀ (coordinateNormAtCenter_pos V hj i), chartDistance_eq_sup V hN hy' hj]
  exact Finset.le_sup (f := fun i =>
      untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) / coordinateNormAtCenter V C τ₀ i) (Finset.mem_univ i)

theorem chartDistance_le_of_forall_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {C : StrictLogChart p n S}
    {j j' : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hy' : IsDistinguished V (j' (C.definingEquation p))) (hj : IsLift V C j τ₀) (e : ℝ≥0)
    (h : ∀ i, untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) ≤ e * coordinateNormAtCenter V C τ₀ i) :
    chartDistance V C j j' ≤ e := by
  rw [chartDistance_eq_sup V hN hy' hj]
  exact Finset.sup_le fun i _ => (div_le_iff₀ (coordinateNormAtCenter_pos V hj i)).2 (h i)

theorem coordinateNormAtCenter_eq_of_chartDistance_lt_one (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {C : StrictLogChart p n S}
    {j j' : S →+* WittVector p O}
    {τ₀ τ₀' : Fin n → O} (hy' : IsDistinguished V (j' (C.definingEquation p))) (hj : IsLift V C j τ₀)
    (hj' : IsLift V C j' τ₀') (hd : chartDistance V C j j' < 1) (i : Fin n) :
    coordinateNormAtCenter V C τ₀' i = coordinateNormAtCenter V C τ₀ i := by
  by_cases hi : i ∈ C.xs
  · rw [← untiltNorm_logFactor_eq_coordinateNormAtCenter V hN hy' hj' i, ← untiltNorm_logFactor_eq_coordinateNormAtCenter V hN hy' hj i]
    have hν : C.logFactor i = C.coord i := if_pos hi
    have h1 := untiltNorm_coord_sub_le_chartDistance_mul V hN hy' hj i
    have h2 := untiltNorm_logFactor_eq_coordinateNormAtCenter V hN hy' hj i
    rw [hν] at h2 ⊢
    apply untiltNorm_eq_of_untiltNorm_sub_lt V hN hy'
    rw [h2]
    calc _ ≤ _ := h1
      _ < 1 * coordinateNormAtCenter V C τ₀ i := mul_lt_mul_of_pos_right hd (coordinateNormAtCenter_pos V hj i)
      _ = _ := one_mul _
  · simp [coordinateNormAtCenter, hi]

theorem chartDistance_swap_le (V : PerfectCompleteValuation p O) (hB1 : UntiltNormLeBoundaryValueMulDist V n S) (hN : UntiltNormIsValuation V) (h12 : UntiltNormSymmUltrametric V)
    (hL : LiftEquationIsDistinguished V n S) (hac : MonicPolynomialsHaveRoots V) {C : StrictLogChart p n S}
    {j j' : S →+* WittVector p O}
    {τ₀ τ₀' : Fin n → O} (hj : IsLift V C j τ₀) (hj' : IsLift V C j' τ₀')
    (hc : IsNear V C j j') (hd : chartDistance V C j j' < 1) : chartDistance V C j' j ≤ chartDistance V C j j' := by
  have hy := hL C j τ₀ hj
  have hy' := hL C j' τ₀' hj'
  have hb := hB1 hac C j j' τ₀ τ₀' hj hj' hc hd
  apply chartDistance_le_of_forall_le V hN hy hj'
  intro i
  rw [coordinateNormAtCenter_eq_of_chartDistance_lt_one V hN hy' hj hj' hd i]
  calc untiltNorm V (j (C.definingEquation p)) (j (C.coord i) - j' (C.coord i))
        ≤ max (untiltNorm V (j' (C.definingEquation p)) (j (C.coord i) - j' (C.coord i)))
          (untiltNorm V (j' (C.definingEquation p)) (j (C.definingEquation p))) := (h12 _ _ hy hy').2 _
    _ ≤ chartDistance V C j j' * coordinateNormAtCenter V C τ₀ i := by
        refine max_le ?_ (hb.trans ?_)
        · rw [untiltNorm_sub_comm V hN hy']
          exact untiltNorm_coord_sub_le_chartDistance_mul V hN hy' hj i
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (valuation_prod_pow_exponent_le_coordinateNormAtCenter V C τ₀ i) (by positivity)

end ChartDistanceUltrametric

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric in
theorem distIsSymmetricUltrametric_of_untiltNormSymmUltrametric {n : ℕ} {S : Type w} [CommRing S] (V : PerfectCompleteValuation p O) (hB1 : UntiltNormLeBoundaryValueMulDist V n S)
    (hN : UntiltNormIsValuation V) (h12 : UntiltNormSymmUltrametric V) (hL : LiftEquationIsDistinguished V n S) : DistIsSymmetricUltrametric V n S := by
  intro hac C j j' j'' τ₀ τ₀' τ₀'' hj hj' hj'' hc' hc'' hd' hd''
  have hs := chartDistance_swap_le V hB1 hN h12 hL hac hj hj' hc' hd'
  refine ⟨le_antisymm hs
    (chartDistance_swap_le V hB1 hN h12 hL hac hj' hj
      (UntiltNormEstimates.isNear_symm (hL C j τ₀ hj) (hL C j' τ₀' hj') hc') (hs.trans_lt hd')), ?_⟩
  have hy := hL C j τ₀ hj
  have hy' := hL C j' τ₀' hj'
  have hy'' := hL C j'' τ₀'' hj''
  have hb' := hB1 hac C j j' τ₀ τ₀' hj hj' hc' hd'
  have hb'' := hB1 hac C j j'' τ₀ τ₀'' hj hj'' hc'' hd''
  set d := max (chartDistance V C j j') (chartDistance V C j j'') with hdd
  set π := V.v (∏ k, τ₀ k ^ C.α k) with hπdef
  have hyy : untiltNorm V (j' (C.definingEquation p)) (j'' (C.definingEquation p)) ≤ π * d := by
    calc untiltNorm V (j' (C.definingEquation p)) (j'' (C.definingEquation p))
          ≤ max (untiltNorm V (j (C.definingEquation p)) (j'' (C.definingEquation p))) (untiltNorm V (j (C.definingEquation p)) (j' (C.definingEquation p))) :=
            (h12 _ _ hy' hy).2 _
      _ = max (untiltNorm V (j'' (C.definingEquation p)) (j (C.definingEquation p))) (untiltNorm V (j' (C.definingEquation p)) (j (C.definingEquation p))) := by
            rw [(h12 _ _ hy'' hy).1, (h12 _ _ hy' hy).1]
      _ ≤ π * d := max_le
            (hb''.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
            (hb'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
  apply chartDistance_le_of_forall_le V hN hy'' hj'
  intro i
  rw [coordinateNormAtCenter_eq_of_chartDistance_lt_one V hN hy' hj hj' hd' i]
  have hπ : π * d ≤ d * coordinateNormAtCenter V C τ₀ i := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (valuation_prod_pow_exponent_le_coordinateNormAtCenter V C τ₀ i) (by positivity)
  have e1 : j'' (C.coord i) - j' (C.coord i) = (j'' (C.coord i) - j (C.coord i)) - (j' (C.coord i) - j (C.coord i)) := by
    ring
  rw [e1]
  refine (untiltNorm_sub_le_max V hN hy'' _ _).trans (max_le ?_ ?_)
  · exact (untiltNorm_coord_sub_le_chartDistance_mul V hN hy'' hj i).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · calc untiltNorm V (j'' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i))
          ≤ max (untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)))
            (untiltNorm V (j' (C.definingEquation p)) (j'' (C.definingEquation p))) := (h12 _ _ hy'' hy').2 _
      _ ≤ d * coordinateNormAtCenter V C τ₀ i := max_le ((untiltNorm_coord_sub_le_chartDistance_mul V hN hy' hj i).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (hyy.trans hπ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
