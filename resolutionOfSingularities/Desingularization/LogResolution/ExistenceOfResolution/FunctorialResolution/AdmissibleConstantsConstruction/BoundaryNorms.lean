import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isLocalRing_of_perfectValuation (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsLocalRing O := by
  have hunit : ∀ a : O, ¬ IsUnit a → Vp.v a < 1 := by
    intro a ha
    refine lt_of_le_of_ne (Vp.le_one a) fun h => ha ?_
    have hd : a ∣ 1 := Vp.dvd_of_le 1 a (by rw [h, map_one])
    exact isUnit_of_dvd_one hd
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one (v := p) (Fact.out : p.Prime).ne_one
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  intro hab
  have h1 := hunit a ha
  have h2 := hunit b hb
  have h3 : Vp.v (a + b) = 1 := by
    obtain ⟨w, hw⟩ := hab.exists_right_inv
    have hw' := congrArg Vp.v hw
    rw [map_mul, map_one] at hw'
    refine le_antisymm (Vp.le_one _) ?_
    by_contra hlt
    push Not at hlt
    have hl := mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt (Vp.le_one w)
    rw [hw'] at hl
    exact lt_irrefl _ hl
  have h4 := Vp.v.map_add a b
  rw [h3] at h4
  exact absurd h4 (not_le.mpr (max_lt h1 h2))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.exists_affineOpen_factorization {R : Type u} [CommRing R] [IsLocalRing R] {Y : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ Y) :
    ∃ (U : Y.affineOpens) (η : Γ(Y, U) →+* R), f = Spec.map (CommRingCat.ofHom η) ≫ U.2.fromSpec := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f.base (IsLocalRing.closedPoint (CommRingCat.of R)))) isOpen_univ
  refine ⟨⟨U, hU⟩, (Y.presheaf.germ U _ hxU ≫ Scheme.stalkClosedPointTo f).hom, ?_⟩
  conv_lhs => rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk f]
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  unfold IsAffineOpen.fromSpecStalk
  rw [← Spec.map_comp_assoc]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.globalIdealOfSpec_comap_fromSpec {Y : Scheme.{u}} (U : Y.affineOpens) {R : Type u} [CommRing R] (η : Γ(Y, U) →+* R)
    (J : Y.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap (Spec.map (CommRingCat.ofHom η) ≫ U.2.fromSpec)) = ((J.ideal U).map η : Set R) := by
  have e2 : J.comap (Spec.map (CommRingCat.ofHom η) ≫ U.2.fromSpec) = _root_.Desingularization.Blowup.specIdealSheaf ((J.ideal U).map η) := by
    rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf J U.2]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap (R := Γ(Y, U)) η (J.ideal U)
  rw [e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (A : Ideal O) : ℝ := sSup ((fun a : O => (Vp.v a : ℝ)) '' (A : Set O))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.bddAbove_valuation_image (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (A : Ideal O) : BddAbove ((fun a : O => (Vp.v a : ℝ)) '' (A : Set O)) :=
  ⟨1, by rintro _ ⟨a, -, rfl⟩; exact_mod_cast Vp.le_one a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_valuationSup (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {A : Ideal O} {a : O} (ha : a ∈ A) : (Vp.v a : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp A :=
  le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.bddAbove_valuation_image Vp A) ⟨a, ha, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_nonneg (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (A : Ideal O) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp A :=
  le_trans (by simp) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_valuationSup Vp A.zero_mem)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_le (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {A : Ideal O} {r : ℝ} (h : ∀ a ∈ A, (Vp.v a : ℝ) ≤ r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp A ≤ r :=
  csSup_le ⟨_, 0, A.zero_mem, rfl⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_top (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp ⊤ = 1 :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_le Vp fun a _ => by exact_mod_cast Vp.le_one a)
    (by simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_valuationSup Vp (Submodule.mem_top : (1 : O) ∈ (⊤ : Ideal O)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_mul (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (A B : Ideal O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp (A * B) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp A * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp B := by
  apply le_antisymm
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_le
    intro x hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, NNReal.coe_mul]
      exact mul_le_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_valuationSup Vp ha) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_valuationSup Vp hb) (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_nonneg Vp A)
    · calc (Vp.v (x + y) : ℝ) ≤ max (Vp.v x : ℝ) (Vp.v y) := by exact_mod_cast Vp.v.map_add x y
        _ ≤ _ := max_le hx hy
  · rcases (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_nonneg Vp B).lt_or_eq with hB | hB
    · rw [← le_div_iff₀ hB]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_le Vp fun a ha => ?_
      rw [le_div_iff₀ hB]
      rcases (show (0 : ℝ) ≤ Vp.v a from by positivity).lt_or_eq with ha0 | ha0
      · rw [← le_div_iff₀' ha0]
        refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_le Vp fun b hb => ?_
        rw [le_div_iff₀' ha0]
        have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_valuationSup Vp (Ideal.mul_mem_mul ha hb)
        rwa [map_mul, NNReal.coe_mul] at hm
      · rw [← ha0, zero_mul]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_nonneg Vp _
    · rw [← hB, mul_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_nonneg Vp _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_eq_valuationSup (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Y : Scheme.{u}} (ρ : Spec (CommRingCat.of O) ⟶ Y) :
    ∃ (U : Y.affineOpens) (η : Γ(Y, U) →+* O), ∀ J : Y.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp ((J.ideal U).map η) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isLocalRing_of_perfectValuation Vp
  obtain ⟨U, η, hρ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.exists_affineOpen_factorization ρ
  refine ⟨U, η, fun J => ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup
  rw [hρ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.globalIdealOfSpec_comap_fromSpec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_mul (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Y : Scheme.{u}} (ρ : Spec (CommRingCat.of O) ⟶ Y) (I J : Y.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ (I * J) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ J := by
  obtain ⟨U, η, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_eq_valuationSup Vp ρ
  rw [h, h, h, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_top (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Y : Scheme.{u}} (ρ : Spec (CommRingCat.of O) ⟶ Y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ ⊤ = 1 := by
  obtain ⟨U, η, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_eq_valuationSup Vp ρ
  rw [h]
  simp only [Scheme.IdealSheafData.ideal_top, Pi.top_apply, Ideal.map_top]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_top Vp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_pow (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Y : Scheme.{u}} (ρ : Spec (CommRingCat.of O) ⟶ Y) (I : Y.IdealSheafData)
    (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ (I ^ n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ I ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_top Vp ρ
  | succ n ih => rw [pow_succ, pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_mul, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_comp (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Y Y' : Scheme.{u}} (ρ : Spec (CommRingCat.of O) ⟶ Y') (g : Y' ⟶ Y)
    (I : Y.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (ρ ≫ g) I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ (I.comap g) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt
  rw [Scheme.IdealSheafData.comap_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
