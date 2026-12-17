import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.IdentityOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.BallStability
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltIdealNorm_le_untiltNorm_monomial (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ) (j : χ.S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) := by
  have hr0 : 1 ≤ X.r0 := by have := X.r0_ge; omega
  have hα : (∏ i, χ.C.coord i ^ χ.C.α i) = (∏ l, χ.C.coord l ^ γ l) ^ X.r0 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hχ.2.2.2.1 i, ← pow_mul, mul_comm]
  have hbd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) := by
    rw [hα, map_pow]
    obtain ⟨k, hk⟩ : ∃ k, X.r0 = k + 1 := ⟨X.r0 - 1, by omega⟩
    rw [hk, pow_succ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le _ _ _ _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨s, hs, rfl⟩
  have hs' : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s ∈
      ((Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Ideal _) : Set _) := by
    rw [← hχ.2.2.2.2.1]
    exact hs
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hs'
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  have hmod : s - a' * ∏ i, χ.C.coord i ^ χ.C.α i ∈ Ideal.span {χ.C.equation p} :=
    Ideal.Quotient.eq.mp (by rw [map_mul, ha])
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmod
  have hj : j s - j a' * j (∏ i, χ.C.coord i ^ χ.C.α i) ∈ Ideal.span {j (χ.C.equation p)} := by
    rw [← map_mul, ← map_sub, ← hb, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod Vp _ hj]
  exact_mod_cast (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le _ _ _ _).trans hbd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id {V : Scheme.{u}} {χ χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j : χ.S →+* WittVector p O}
    {jB : χB.S →+* WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 V) χ j χB jB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ χB j jB := by
  obtain ⟨h, e⟩ := h
  exact ⟨h, by simpa only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, Category.comp_id, Category.assoc] using e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.stableOverBase_of_isBallStable {sB : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (J : Bs.X.V.IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable Bs.X J) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable Bs Bs.X (𝟙 Bs.X.V) J := by
  refine ⟨hJ, ?_⟩
  intro O _ _ _ Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hM
  obtain ⟨χB, LB, γB, jB, jB', hχB, -, hjB, hjB', hI, hI', hSC, hd⟩ := hM
  have hS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hI
  have hS' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hI'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p _ J O Vp χ χB j jB hj hjB hS, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p _ J O Vp χ' χB j' jB' hj' hjB' hS']
  refine hJ.2.2 O Vp hAC hSF χB LB γB hχB jB jB' hjB hjB' hSC ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p _ Bs.X.π O Vp χ χB j jB hj hjB hS] at hd
  have h0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χB jB Bs.X.π := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
    exact Real.sSup_nonneg (by rintro r ⟨s, -, rfl⟩; positivity)
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltIdealNorm_le_untiltNorm_monomial Vp Bs.X χB hχB jB
  have hle1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jB (χB.C.equation p)) (jB (∏ l, χB.C.coord l ^ γB l)) : ℝ) ≤ 1 := by
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one _ _ _
  calc _ < _ := hd
    _ ≤ _ := pow_le_of_le_one h0 (h1.trans hle1) (by have := Bs.one_le_N; omega)
    _ ≤ _ := h1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.BallStability
