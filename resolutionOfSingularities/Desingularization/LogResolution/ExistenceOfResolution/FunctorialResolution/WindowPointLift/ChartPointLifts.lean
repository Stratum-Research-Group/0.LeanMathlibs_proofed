import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.nnreal_eq_one_of_mul_eq_one_of_le_one {a b : NNReal} (h : a * b = 1) (ha : a ≤ 1) (hb : b ≤ 1) : a = 1 := by
  by_contra hne
  have hlt : a < 1 := lt_of_le_of_ne ha hne
  have : a * b < 1 := by
    calc a * b ≤ a := mul_le_of_le_one_right zero_le hb
      _ < 1 := hlt
  rw [h] at this
  exact lt_irrefl _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.chart_points_lift_of_exact_tilt (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointsLift.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.TiltPointsLiftExactly.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointsLiftWithTiltPoints.{u} p := by
  intro s X X' f hf O _ _ _ Vp hAC hF χ L γ hχ j τb hj hc Q hQ
  obtain ⟨χ', L', γ', hχ', Φ, φq, φb, hq, hb, hcc, hsmb, hcol, η', hη1, hη2⟩ :=
    h1 s X X' f hf O Vp hAC hF χ L γ hχ j hj Q hQ
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hj.2
  obtain ⟨htm, hmul, -, -, -, hle1, hcong, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (χ.C.equation p)) hξ
  obtain ⟨τ₀, hL⟩ := hj.1
  have hφ : ∀ x : χ.S, η' (Ideal.Quotient.mk _ (Φ.Φ x)) = Ideal.Quotient.mk _ (j x) := by
    intro x
    have e1 : Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (Φ.Φ x) = φq (Ideal.Quotient.mk _ x) := by
      rw [← RingHom.comp_apply, ← hq]
      rfl
    rw [e1, ← RingHom.comp_apply, hη2]
    rfl
  have hcond : ∃ a : WittVector p O, Ideal.Quotient.mk _ a =
      η' (Ideal.Quotient.mk _ (∏ i, χ'.C.coord i ^ χ'.C.α i)) ∧
      0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a < 1 := by
    obtain ⟨wi, hwi⟩ := Φ.wπ_unit.exists_right_inv
    obtain ⟨b, hb'⟩ := Ideal.Quotient.mk_surjective (η' (Ideal.Quotient.mk _ wi))
    obtain ⟨b2, hb2⟩ := Ideal.Quotient.mk_surjective (η' (Ideal.Quotient.mk _ Φ.wπ))
    have hxa : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
      rw [map_prod]
      let N : WittVector p O →* NNReal := ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)), hunit 1 isUnit_one⟩, hmul⟩
      have hN : ∀ x, N x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) x := fun _ => rfl
      rw [← hN, map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, map_pow, hN]
      by_cases hi : i ∈ χ.C.xs
      · obtain ⟨w, hw, hjt⟩ := hL.1 i hi
        rw [hjt, hmul, htm, hunit _ hw, mul_one]
      · rw [χ.C.α_zero i hi, pow_zero, pow_zero]
    have hb1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) b = 1 := by
      have hbb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (b * b2) = 1 := by
        rw [hcong (b * b2) 1, hunit 1 isUnit_one]
        rw [← Ideal.Quotient.eq, map_mul, hb', hb2, ← map_mul, ← map_mul, mul_comm wi, hwi, map_one, map_one,
          map_one]
      rw [hmul] at hbb
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.nnreal_eq_one_of_mul_eq_one_of_le_one hbb (hle1 b) (hle1 b2)
    refine ⟨j (∏ i, χ.C.coord i ^ χ.C.α i) * b, ?_, ?_, ?_⟩
    · have e2 : Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ i, χ'.C.coord i ^ χ'.C.α i) =
          Ideal.Quotient.mk _ (Φ.Φ (∏ i, χ.C.coord i ^ χ.C.α i)) * Ideal.Quotient.mk _ wi := by
        rw [Φ.hπ, ← map_mul, mul_assoc, hwi, mul_one]
      rw [e2, map_mul, map_mul η', hφ, hb']
    · rw [hmul, hxa, hb1, mul_one]
      refine pos_iff_ne_zero.mpr fun h0 => hL.2.1 (Vp.eq_zero _ h0)
    · rw [hmul, hxa, hb1, mul_one]
      exact hL.2.2
  obtain ⟨j', hj', hspan, hmod⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p X'.V χ' O Vp hAC hF (j (χ.C.equation p)) hξ η' hcond
  have hcg : ∀ x, j' (Φ.Φ x) - j x ∈ Ideal.span {j (χ.C.equation p)} := by
    intro x
    rw [← Ideal.Quotient.eq, hmod, hφ]
  obtain ⟨τb', hc', hτ⟩ := hE s X X' f hf χ L γ hχ χ' L' γ' hχ' Φ φq φb hq hb hcc hsmb hcol O Vp hAC hF j τb
    ⟨⟨τ₀, hL⟩, hξ⟩ hc j' hj' hspan hcg
  refine ⟨χ', L', γ', hχ', Φ, φq, φb, hq, hb, hcc, hsmb, hcol, j', τb', hj', hc', hτ, hspan.symm, ?_⟩
  rw [← hη1, ← Category.assoc, ← Spec.map_comp]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
  congr 2
  ext x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [← hmod]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointLifts
