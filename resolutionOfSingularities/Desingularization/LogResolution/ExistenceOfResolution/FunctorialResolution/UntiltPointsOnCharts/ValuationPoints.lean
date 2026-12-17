import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.LiftingConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.MinimalPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ValuationPoints
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.isUnit_of_untiltRingNorm_eq_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x = 1) : IsUnit x := by
  obtain ⟨-, hD, hmul, -, h0, hιn, hint⟩ := hC ξ hξ
  have := hD
  have hx0 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) x ≠ 0 := by
    intro hz
    have := (h0 _).2 hz
    rw [hιn, h] at this
    exact one_ne_zero this
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ 1 = 1 := by
    rw [← map_one (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)), hιn, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_one Vp ξ hC hξ]
  have hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) x)⁻¹ = 1 := by
    have := hmul (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) x)⁻¹ (algebraMap _ _ x)
    rw [inv_mul_cancel₀ hx0, hιn, h, mul_one, h1] at this
    exact this.symm
  obtain ⟨y, hy⟩ := (hint _).1 hz.le
  refine isUnit_iff_exists_inv.2 ⟨y, ?_⟩
  apply IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)
  rw [map_mul, hy, map_one, mul_inv_cancel₀ hx0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.valuation_eq_one_of_isUnit {R : Type u} [CommRing R] (w : Valuation R ℝ≥0) (hw : ∀ a, w a ≤ 1) {y : R} (hy : IsUnit y) :
    w y = 1 := by
  obtain ⟨v, rfl⟩ := hy
  have h := congrArg w v.mul_inv
  rw [map_mul, map_one] at h
  apply le_antisymm (hw _)
  by_contra hlt
  push Not at hlt
  have : w (v : R) * w (↑v⁻¹ : R) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (hw _)) hlt
  exact absurd h (ne_of_lt this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ringHom_uliftInt_apply {R : Type u} [CommRing R] (f : ULift.{u} ℤ →+* R) (a : ULift.{u} ℤ) : f a = (a.down : R) := by
  have := RingHom.congr_fun
    (RingHom.ext_int (f.comp ULift.ringEquiv.symm.toRingHom) (Int.castRingHom R)) a.down
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_isUnit_mul_mem_adjoin_int {R : Type u} [CommRing R] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* R) (G : Finset R)
    (hG : @Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R _ _ φ.toAlgebra (G : Set R) = ⊤) (z : R) :
    ∃ m : Algebra.adjoin ℤ (G : Set R), IsUnit (m : R) ∧ z * m ∈ Algebra.adjoin ℤ (G : Set R) := by
  let _ := φ.toAlgebra
  have hz : z ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (G : Set R) := by rw [hG]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by simp, by simpa using Algebra.subset_adjoin hx⟩
  | algebraMap r =>
    obtain ⟨⟨x, n⟩, hxn⟩ := IsLocalization.surj (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) r
    have hmem : ∀ k : ℤ, (k : R) ∈ Algebra.adjoin ℤ (G : Set R) := fun k => intCast_mem _ k
    refine ⟨⟨((n : ULift.{u} ℤ).down : R), hmem _⟩, ?_, ?_⟩
    · show IsUnit ((n : ULift.{u} ℤ).down : R)
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ringHom_uliftInt_apply (φ.comp (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))]
      exact (IsLocalization.map_units (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) n).map φ
    · show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R r * ((n : ULift.{u} ℤ).down : R) ∈ _
      have h2 := congrArg φ hxn
      rw [map_mul] at h2
      have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ringHom_uliftInt_apply (φ.comp (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (n : ULift.{u} ℤ)
      have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ringHom_uliftInt_apply (φ.comp (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) x
      simp only [RingHom.comp_apply] at e1 e2
      rw [RingHom.algebraMap_toAlgebra, ← e1, h2, e2]
      exact hmem _
  | add x y _ _ hx hy =>
    obtain ⟨m1, hu1, h1⟩ := hx
    obtain ⟨m2, hu2, h2⟩ := hy
    refine ⟨m1 * m2, by simpa using hu1.mul hu2, ?_⟩
    have : (x + y) * ((m1 * m2 : Algebra.adjoin ℤ (G : Set R)) : R) = (x * m1) * m2 + (y * m2) * m1 := by
      push_cast; ring
    rw [this]
    exact add_mem (mul_mem h1 m2.2) (mul_mem h2 m1.2)
  | mul x y _ _ hx hy =>
    obtain ⟨m1, hu1, h1⟩ := hx
    obtain ⟨m2, hu2, h2⟩ := hy
    refine ⟨m1 * m2, by simpa using hu1.mul hu2, ?_⟩
    have : (x * y) * ((m1 * m2 : Algebra.adjoin ℤ (G : Set R)) : R) = (x * m1) * (y * m2) := by
      push_cast; ring
    rw [this]
    exact mul_mem h1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_untilt_point_of_valuation : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.AffineValuationsHaveUntiltPoints.{u} p := by
  intro O _ _ _ Vp hAC hF1 R _ φ hφ w hw hwp
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨G, hG⟩ := @Algebra.FiniteType.out (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R _ _ φ.toAlgebra hφ
  let R₀ : Subalgebra ℤ R := Algebra.adjoin ℤ (G : Set R)
  have hft : Algebra.FiniteType ℤ R₀ :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset G)
  let w₀ : R₀ → ℝ≥0 := fun a => w a
  have hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w₀ := ⟨by simp [w₀], by simp [w₀], fun x y => by simp [w₀],
    fun x y => by simp [w₀, w.map_add (x : R) y]⟩
  have hpl : w₀ (p : R₀) < 1 := by simpa [w₀] using hwp
  obtain ⟨ξ, η₀, hξ, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsPointOfSeminorm Vp hAC hF1 R₀ w₀ hs (fun x => hw x) hpl
  let M : Submonoid R₀ := (IsUnit.submonoid R).comap (algebraMap R₀ R)
  have hL : IsLocalization M R := by
    refine ⟨fun y => y.2, fun z => ?_, fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩⟩
    obtain ⟨m, hm, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_isUnit_mul_mem_adjoin_int φ G hG z
    exact ⟨⟨⟨z * m, hz⟩, ⟨m, hm⟩⟩, rfl⟩
  have hunit : ∀ y : M, IsUnit (η₀ y) := fun y =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.isUnit_of_untiltRingNorm_eq_one Vp ξ hC hξ _ (by rw [hn]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.valuation_eq_one_of_isUnit w hw y.2)
  have := hL
  refine ⟨ξ, hξ, IsLocalization.lift (M := M) (S := R) (g := η₀) hunit, fun r => ?_⟩
  obtain ⟨⟨x, m⟩, hxm⟩ := IsLocalization.surj M r
  have h1 := congrArg (IsLocalization.lift (M := M) (S := R) (g := η₀) hunit) hxm
  rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
  have h2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ) h1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hC hξ, hn, hn] at h2
  have hm1 : w₀ (m : R₀) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.valuation_eq_one_of_isUnit w hw m.2
  rw [hm1, mul_one] at h2
  rw [h2]
  show w x = w r
  have : (x : R) = r * m := hxm.symm
  rw [this, map_mul]
  have : w ((m : R₀) : R) = 1 := hm1
  rw [this, mul_one]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ValuationPoints
