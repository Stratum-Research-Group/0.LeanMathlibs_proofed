import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.ClosedGraphModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormSums
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PrincipalIdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.NormBound
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.SpecIdealSheafComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PointIdealNorms
open AlgebraicGeometry CategoryTheory

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.globalIdealOfSpec_idealSheafOfIdeal {R : Type u} [CommRing R] (I : Ideal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (_root_.Desingularization.Blowup.specIdealSheaf I) = (I : Set R) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I := by
      rw [← _root_.Desingularization.Blowup.specIdealSheaf_ideal_top]; exact hy
    have := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom hy'
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id] at this
    exact this
  · intro hx
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x, ?_, by simp⟩
    show _ ∈ (_root_.Desingularization.Blowup.specIdealSheaf I).ideal ⟨⊤, isAffineOpen_top _⟩
    rw [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top]
    exact Ideal.mem_map_of_mem _ hx

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {V : Scheme.{u}}
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ V) (J : V.IdealSheafData) : ℝ :=
  sSup {r | ∃ x : WittVector p O, Ideal.Quotient.mk _ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap g) ∧ r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x : ℝ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm_set_bddAbove (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {V : Scheme.{u}}
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ V) (J : V.IdealSheafData) :
    BddAbove {r | ∃ x : WittVector p O, Ideal.Quotient.mk _ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap g) ∧ r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x : ℝ)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨x, -, rfl⟩
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.uNorm_le_one Vp _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm_set_nonempty (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {V : Scheme.{u}}
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ V) (J : V.IdealSheafData) :
    {r | ∃ x : WittVector p O, Ideal.Quotient.mk _ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap g) ∧ r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x : ℝ)}.Nonempty :=
  ⟨_, 0, by rw [map_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.zero_mem_globalIdealOfSpec _, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_eq_pointIdealNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (J : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) J := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (χ.C.equation p)) hd
  set η := Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))) with hη
  obtain ⟨I0, hI0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J.comap χ.c)
  have hc : J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) = _root_.Desingularization.Blowup.specIdealSheaf (I0.map η) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
    rw [Scheme.IdealSheafData.comap_comp, hI0, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.comap_specIdealSheaf_specMap]
  have hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c) = (I0 : Set _) := by rw [hI0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.globalIdealOfSpec_idealSheafOfIdeal]
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j)) = (I0.map η : Set _) := by rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.globalIdealOfSpec_idealSheafOfIdeal]
  have hU0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg _ _ _ _
  apply le_antisymm
  · apply csSup_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_nonempty Vp χ j J)
    rintro r ⟨s, hs, rfl⟩
    apply le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm_set_bddAbove Vp _ _ J)
    refine ⟨j s, ?_, rfl⟩
    rw [hT, SetLike.mem_coe]
    have : Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j s) = η (Ideal.Quotient.mk _ s) := by
      rw [hη, Ideal.quotientMap_mk]
    rw [this]
    rw [hS] at hs
    exact Ideal.mem_map_of_mem _ hs
  · apply csSup_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm_set_nonempty Vp _ _ J)
    rintro r ⟨x, hx, rfl⟩
    rw [hT, SetLike.mem_coe] at hx
    have cong : ∀ x y : WittVector p O, Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) x = Ideal.Quotient.mk _ y →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) y := fun x y h =>
      hN.2.2.2.2.2.2.1 x y (Ideal.Quotient.eq.mp h)
    suffices H : ∀ y ∈ Ideal.map η I0, ∀ x : WittVector p O, Ideal.Quotient.mk _ x = y →
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) x : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J from H _ hx x rfl
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, ha, rfl⟩ x hx'
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      have e : Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) x = Ideal.Quotient.mk _ (j s) := by
        rw [hx', hη, Ideal.quotientMap_mk]
      rw [cong _ _ e]
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNorm_le_untiltIdealNorm
      rw [hS]; exact ha
    · intro x hx'
      rw [cong x 0 (by rw [hx', map_zero]), (hN.2.2.2.2.1 0).mpr (Submodule.zero_mem _)]
      exact hU0
    · intro y₁ y₂ _ _ h₁ h₂ x hx'
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      rw [cong x (x₁ + x₂) (by rw [hx', map_add])]
      calc (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (x₁ + x₂) : ℝ)
          ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) x₁ : ℝ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) x₂) := by
            exact_mod_cast hN.2.2.1 _ _
        _ ≤ _ := max_le (h₁ x₁ rfl) (h₂ x₂ rfl)
    · intro a y _ h x hx'
      obtain ⟨xa, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨xy, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [cong x (xa * xy) (by rw [hx', smul_eq_mul, map_mul]), hN.2.1, NNReal.coe_mul]
      calc (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) xa : ℝ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) xy
          ≤ 1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J :=
            mul_le_mul (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.uNorm_le_one Vp _ _) (h xy rfl) (NNReal.coe_nonneg _) zero_le_one
        _ = _ := one_mul _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm_comp (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {W V : Scheme.{u}}
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ W) (ρ : W ⟶ V) (J : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm Vp ξ (g ≫ ρ) J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm Vp ξ g (J.comap ρ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm
  rw [Scheme.IdealSheafData.comap_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm_quotEquivOfEq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ'} = Ideal.span {ξ}) {V : Scheme.{u}}
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ'})) ⟶ V) (J : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm Vp ξ (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ g) J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm Vp ξ' g J := by
  obtain ⟨I', hI'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J.comap g)
  have hc : J.comap (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ g) =
      _root_.Desingularization.Blowup.specIdealSheaf (I'.map (Ideal.quotEquivOfEq h).toRingHom) := by
    rw [Scheme.IdealSheafData.comap_comp, hI', _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.comap_specIdealSheaf_specMap]
  have hu : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x := fun x => by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm, Ideal.span_insert, h]
  have hmem : ∀ x : WittVector p O, Ideal.Quotient.mk (Ideal.span {ξ}) x ∈ I'.map (Ideal.quotEquivOfEq h).toRingHom ↔
      Ideal.Quotient.mk (Ideal.span {ξ'}) x ∈ I' := by
    intro x
    have e : Ideal.Quotient.mk (Ideal.span {ξ}) x = (Ideal.quotEquivOfEq h).toRingHom (Ideal.Quotient.mk _ x) := by
      simp [Ideal.quotEquivOfEq_mk]
    constructor
    · intro hx
      rw [e] at hx
      obtain ⟨y, hy, hye⟩ := (Ideal.mem_map_iff_of_surjective _ (Ideal.quotEquivOfEq h).surjective).mp hx
      have hinj : y = Ideal.Quotient.mk (Ideal.span {ξ'}) x := (Ideal.quotEquivOfEq h).injective hye
      rw [← hinj]; exact hy
    · intro hx
      rw [e]
      exact Ideal.mem_map_of_mem _ hx
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm
  rw [hc, hI', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.globalIdealOfSpec_idealSheafOfIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.globalIdealOfSpec_idealSheafOfIdeal]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hmem, hu]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_comap (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormComap.{u} p := by
  intro W V ρ O _ _ _ Vp χ' j' χ j hch' hch hI J
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_eq_pointIdealNorm Vp χ' j' hch'.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_eq_pointIdealNorm Vp χ j hch.2]
  obtain ⟨h, hcomp⟩ := hI
  rw [← hcomp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm_quotEquivOfEq Vp h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.pointIdealNorm_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PointIdealNorms
