import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.NonarchimedeanNorms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltRingLocality
open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.comp {R A : Type*} [CommRing R] [CommRing A] {nm : A → ℝ≥0} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm nm) (f : R →+* A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm (fun x => nm (f x)) where
  map_mul x y := by simp only [map_mul, h.map_mul]
  map_add_le_max x y := by simp only [map_add]; exact h.map_add_le_max _ _
  map_one := by simp only [map_one, h.map_one]
  map_zero := by simp only [map_zero, h.map_zero]
  le_one x := h.le_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_valuation (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm (fun a : O => Vp.v a) where
  map_mul x y := Vp.v.map_mul x y
  map_add_le_max x y := Vp.v.map_add x y
  map_one := Vp.v.map_one
  map_zero := Vp.v.map_zero
  le_one x := Vp.le_one x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isUnit_of_valuation_eq_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {a : O} (ha : Vp.v a = 1) : IsUnit a :=
  isUnit_of_dvd_one (Vp.dvd_of_le 1 a (by rw [ha, Vp.v.map_one]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLocalRing_of_perfectValuation (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsLocalRing O := by
  have hnt : Nontrivial O := ⟨⟨0, 1, fun h => by
    have := congrArg Vp.v h
    rw [Vp.v.map_zero, Vp.v.map_one] at this
    exact zero_ne_one this⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => ?_)
  by_cases ha : Vp.v a = 1
  · exact Or.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isUnit_of_valuation_eq_one Vp ha)
  · right
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isUnit_of_valuation_eq_one Vp
    have hlt : Vp.v a < 1 := lt_of_le_of_ne (Vp.le_one a) ha
    have h1 : Vp.v (1 : O) ≤ max (Vp.v (1 - a)) (Vp.v a) := by
      have := Vp.v.map_add (1 - a) a
      rwa [sub_add_cancel] at this
    rw [Vp.v.map_one] at h1
    refine le_antisymm (Vp.le_one _) ?_
    rcases le_max_iff.1 h1 with h | h
    · exact h
    · exact absurd h (not_le.mpr hlt)

section
variable (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
include hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isDomain_untiltRing : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_untiltNorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ) := by
  obtain ⟨-, hdom, hmul, hadd, hzero, halg, hle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ
  have hone : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ 1 = 1 := by
    have h1 := hmul 1 1
    rw [mul_one] at h1
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ 1 ≠ 0 := fun h => one_ne_zero ((hzero 1).1 h)
    exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  refine ⟨fun x y => ?_, fun x y => ?_, ?_, ?_, fun x => ?_⟩
  · rw [← halg, ← halg, ← halg, map_mul, hmul]
  · rw [← halg, ← halg, ← halg, map_add]; exact hadd _ _
  · rw [← halg, map_one, hone]
  · rw [← halg, map_zero]; exact (hzero 0).2 rfl
  · rw [← halg]; exact (hle _).2 ⟨x, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isUnit_of_untiltNorm_eq_one {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x = 1) : IsUnit x := by
  obtain ⟨-, hdom, hmul, hadd, hzero, halg, hle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ
  have hx0 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) x ≠ 0 := by
    intro h0
    rw [← halg, h0, (hzero 0).2 rfl] at hx
    exact zero_ne_one hx
  set z := (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) x)⁻¹
  have hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ z = 1 := by
    have h1 := hmul z (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) x)
    rw [inv_mul_cancel₀ hx0, halg, hx, mul_one] at h1
    have hone := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_untiltNorm Vp hξ).map_one
    rw [← halg, map_one] at hone
    rw [← h1, hone]
  obtain ⟨x', hx'⟩ := (hle z).1 hz.le
  have hm : x * x' = 1 := by
    apply IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)
    rw [map_mul, hx', map_one, mul_inv_cancel₀ hx0]
  exact ⟨⟨x, x', hm, by rw [mul_comm]; exact hm⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLocalRing_untiltRing : IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isDomain_untiltRing Vp hξ
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_untiltNorm Vp hξ
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => ?_)
  by_cases ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ a = 1
  · exact Or.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isUnit_of_untiltNorm_eq_one Vp hξ ha)
  · right
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isUnit_of_untiltNorm_eq_one Vp hξ
    have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ a < 1 := lt_of_le_of_ne (hN.le_one a) ha
    have h1 := hN.map_add_le_max (1 - a) a
    rw [sub_add_cancel, hN.map_one] at h1
    refine le_antisymm (hN.le_one _) ?_
    rcases le_max_iff.1 h1 with h | h
    · exact h
    · exact absurd h (not_le.mpr hlt)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_nnreal_isLUB_of_isLUB_coe {α : Type*} {S : Set α} {g : α → ℝ≥0} {M : ℝ} (hM : IsLUB ((fun x => (g x : ℝ)) '' S) M)
    {x0 : α} (hx0 : x0 ∈ S) : ∃ M' : ℝ≥0, (M' : ℝ) = M ∧ IsLUB (g '' S) M' := by
  have hM0 : 0 ≤ M := le_trans (g x0).2 (hM.1 ⟨x0, hx0, rfl⟩)
  refine ⟨⟨M, hM0⟩, rfl, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (show ((g x : ℝ)) ≤ M from hM.1 ⟨x, hx, rfl⟩)
  · intro b hb
    have : M ≤ b := hM.2 (by rintro _ ⟨x, hx, rfl⟩; exact NNReal.coe_le_coe.2 (hb ⟨x, hx, rfl⟩))
    exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltRingLocality
