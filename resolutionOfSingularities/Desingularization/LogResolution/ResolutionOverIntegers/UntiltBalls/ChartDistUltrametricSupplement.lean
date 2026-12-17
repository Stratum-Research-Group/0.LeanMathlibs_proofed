import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ₀ : Fin n → O) (i : Fin n) : ℝ≥0 :=
  if i ∈ C.xs then V.v (τ₀ i) else 1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_eq_of_sub_lt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (a b : WittVector p O)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (a - b) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b := by
  have hadd := (hN ξ hξ).2.2.1
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b := by
    have h' := hadd (a - b) b
    rw [sub_add_cancel] at h'
    exact h'.trans (max_le h.le le_rfl)
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (a - b)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a) := by
    have h' := hadd (-(a - b)) a
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_neg V hN hξ] at h'
    rwa [neg_sub, sub_add_cancel] at h'
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h (not_lt.2 h3)
  · exact le_antisymm h1 h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_logCoordOrOne (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.logCoordOrOne i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius
  split_ifs with hi
  · obtain ⟨w, hw, he⟩ := hj.1 i hi
    rw [he, (hN ξ hξ).2.1, (hN ξ hξ).1, (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
  · rw [map_one]
    exact (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.valuation_prod_pow_le_coordRadius (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ₀ : Fin n → O) (i : Fin n) :
    V.v (∏ k, τ₀ k ^ C.α k) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_pos (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (i : Fin n) : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius
  split_ifs with hi
  · rw [pos_iff_ne_zero]
    intro h0
    apply hj.2.1
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [V.eq_zero _ h0]
    exact zero_pow (by have := C.α_pos i hi; omega)
  · exact one_pos

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_eq_sup (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {j j' : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hy' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p))) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' = Finset.univ.sup fun i =>
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) / _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  exact Finset.sup_congr rfl fun i _ => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_logCoordOrOne V hN hy' hj i]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_coord_sub_le_chartDist_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {j j' : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hy' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p))) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := by
  rw [← div_le_iff₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_pos V hj i), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_eq_sup V hN hy' hj]
  exact Finset.le_sup (f := fun i =>
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) / _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i) (Finset.mem_univ i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_le_of_forall_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {j j' : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hy' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p))) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (e : ℝ≥0)
    (h : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) ≤ e * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' ≤ e := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_eq_sup V hN hy' hj]
  exact Finset.sup_le fun i _ => (div_le_iff₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_pos V hj i)).2 (h i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_eq_of_chartDist_lt_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {j j' : S →+* WittVector p O}
    {τ₀ τ₀' : Fin n → O} (hy' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p))) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀' i = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := by
  by_cases hi : i ∈ C.xs
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_logCoordOrOne V hN hy' hj' i, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_logCoordOrOne V hN hy' hj i]
    have hν : C.logCoordOrOne i = C.coord i := if_pos hi
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_coord_sub_le_chartDist_mul V hN hy' hj i
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_logCoordOrOne V hN hy' hj i
    rw [hν] at h2 ⊢
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_eq_of_sub_lt V hN hy'
    rw [h2]
    calc _ ≤ _ := h1
      _ < 1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := mul_lt_mul_of_pos_right hd (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_pos V hj i)
      _ = _ := one_mul _
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius, hi]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.hasSameCenter_symm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {j j' : S →+* WittVector p O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j' j := fun s => by
  rw [← neg_sub, map_neg, Valuation.map_neg]
  exact h s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_symm_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hB1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNormLeDist V n S) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (h12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormSymmUltrametric V)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.EquationAtLiftIsDistinguished V n S) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j j' : S →+* WittVector p O}
    {τ₀ τ₀' : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀')
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j' j ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' := by
  have hy := hL C j τ₀ hj
  have hy' := hL C j' τ₀' hj'
  have hb := hB1 hac C j j' τ₀ τ₀' hj hj' hc hd
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_le_of_forall_le V hN hy hj'
  intro i
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_eq_of_chartDist_lt_one V hN hy' hj hj' hd i]
  calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (C.coord i) - j' (C.coord i))
        ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.coord i) - j' (C.coord i)))
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.equation p))) := (h12 _ _ hy hy').2 _
    _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := by
        refine max_le ?_ (hb.trans ?_)
        · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_sub_comm V hN hy']
          exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_coord_sub_le_chartDist_mul V hN hy' hj i
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.valuation_prod_pow_le_coordRadius V C τ₀ i) (by positivity)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDistUltrametric_of_chartEquationNormLeDist {n : ℕ} {S : Type w} [CommRing S] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hB1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNormLeDist V n S)
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (h12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormSymmUltrametric V) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.EquationAtLiftIsDistinguished V n S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistUltrametric V n S := by
  intro hac C j j' j'' τ₀ τ₀' τ₀'' hj hj' hj'' hc' hc'' hd' hd''
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_symm_le V hB1 hN h12 hL hac hj hj' hc' hd'
  refine ⟨le_antisymm hs
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_symm_le V hB1 hN h12 hL hac hj' hj (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.hasSameCenter_symm V hc') (hs.trans_lt hd')), ?_⟩
  have hy := hL C j τ₀ hj
  have hy' := hL C j' τ₀' hj'
  have hy'' := hL C j'' τ₀'' hj''
  have hb' := hB1 hac C j j' τ₀ τ₀' hj hj' hc' hd'
  have hb'' := hB1 hac C j j'' τ₀ τ₀'' hj hj'' hc'' hd''
  set d := max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j'') with hdd
  set π := V.v (∏ k, τ₀ k ^ C.α k) with hπdef
  have hyy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j'' (C.equation p)) ≤ π * d := by
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j'' (C.equation p))
          ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j'' (C.equation p))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j' (C.equation p))) :=
            (h12 _ _ hy' hy).2 _
      _ = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' (C.equation p)) (j (C.equation p))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.equation p))) := by
            rw [(h12 _ _ hy'' hy).1, (h12 _ _ hy' hy).1]
      _ ≤ π * d := max_le
            (hb''.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
            (hb'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.chartDist_le_of_forall_le V hN hy'' hj'
  intro i
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_eq_of_chartDist_lt_one V hN hy' hj hj' hd' i]
  have hπ : π * d ≤ d * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.valuation_prod_pow_le_coordRadius V C τ₀ i) (by positivity)
  have e1 : j'' (C.coord i) - j' (C.coord i) = (j'' (C.coord i) - j (C.coord i)) - (j' (C.coord i) - j (C.coord i)) := by
    ring
  rw [e1]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_sub_le_max V hN hy'' _ _).trans (max_le ?_ ?_)
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_coord_sub_le_chartDist_mul V hN hy'' hj i).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' (C.equation p)) (j' (C.coord i) - j (C.coord i))
          ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)))
            (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j'' (C.equation p))) := (h12 _ _ hy'' hy').2 _
      _ ≤ d * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C τ₀ i := max_le ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_coord_sub_le_chartDist_mul V hN hy' hj i).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (hyy.trans hπ)

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
