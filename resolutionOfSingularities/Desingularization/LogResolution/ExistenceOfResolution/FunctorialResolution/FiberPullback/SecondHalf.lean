import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FirstValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.TowerStages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SecondHalves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SecondHalf
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.saturation_unit_mul_iff {R : Type*} [CommRing R] (A : Ideal R) {u t b : R} (hu : IsUnit u) :
    (∃ k : ℕ, (u * t) ^ k * b ∈ A) ↔ ∃ k : ℕ, t ^ k * b ∈ A := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    obtain ⟨v, rfl⟩ := hu
    have : t ^ k * b = ((v⁻¹ : Rˣ) : R) ^ k * (((v : R) * t) ^ k * b) := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    rw [this]
    exact A.mul_mem_left _ hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [mul_pow, mul_assoc]
    exact A.mul_mem_left _ hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.second_half_pullback (hPC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap.{u}) (hMC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapMulIdealSheaf.{u}) (hFL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff.{u} p)
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap.{u} p) (hKU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p) (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SaturationCommutesWithFlatPullback.{u})
    {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr)
    {Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (f' : Er'.EE ⟶ Er.EE) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f') (hr : Er'.r0 = Er.r0)
    (hc : Er'.c = Er.c ∨ Er'.I = ⊤) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (hN : 2 ≤ κ.N) (hh : κ.h + 3 ≤ κ.N)
    {s : ℕ} (Y Y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (gL : Y'.V ⟶ Y.V) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom Y Y' gL) (ρY : Y.V ⟶ Er.EE) (ρY' : Y'.V ⟶ Er'.EE)
    (hρ : ρY' ≫ f' = gL ≫ ρY) (hYπ : Y.π = Er.boundaryIdeal.comap ρY) (hYπ' : Y'.π = Er'.boundaryIdeal.comap ρY')
    (hYT' : Y'.Tm = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er'.T'})).comap ρY')
    (V1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ι : V1.V ⟶ Y.V) (Ka Kb I2 : V1.V.IdealSheafData) (T2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower V1)
    (J2 K2 : ∀ j, (T2.level j).2.V.IdealSheafData) (Ifff : (T2.level κ.L').2.V.IdealSheafData)
    (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ Er Y ρY V1 ι Ka Kb I2 T2 J2 K2 Ifff)
    (V1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ι' : V1'.V ⟶ Y'.V) (Ka' Kb' I2' : V1'.V.IdealSheafData) (T2' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower V1')
    (J2' K2' : ∀ j, (T2'.level j).2.V.IdealSheafData) (Ifff' : (T2'.level κ.L').2.V.IdealSheafData)
    (H' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ Er' Y' ρY' V1' ι' Ka' Kb' I2' T2' J2' K2' Ifff') :
    ∃ g2 : (T2'.level κ.L').2.V ⟶ (T2.level κ.L').2.V,
      IsPullback g2 (T2'.toBase κ.L' ≫ ι') (T2.toBase κ.L' ≫ ι) gL ∧ Ifff' = Ifff.comap g2 ∧
      ∀ j : Fin κ.L', (K2' j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T2' κ.L' j j.2.le) =
        ((K2 j).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T2 κ.L' j j.2.le)).comap g2 := by
  obtain ⟨g1, hpb1, hg1, hI2e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.first_valuation_pullback hPC hMC hFL hK hKU f' hf hr hc κ hN hh Y Y' gL hg ρY ρY' hρ hYπ hYπ'
    hYT' V1 ι Ka Kb I2 T2 J2 K2 Ifff H V1' ι' Ka' Kb' I2' T2' J2' K2' Ifff' H'
  have hT2 := H.2.2.2.2.2.1
  have hT2' := H'.2.2.2.2.2.1
  have hsat := H.2.2.2.2.2.2
  have hsat' := H'.2.2.2.2.2.2
  obtain ⟨-, hii⟩ := hTP Tr hR s V1 V1' g1 hg1 I2 κ.L' κ.Θ2 κ.D2 T2 J2 K2 hT2
  obtain ⟨fs, hfs0, hsq⟩ := hii T2' J2' K2' (hI2e ▸ hT2')
  have hrho := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.tower_stage_isPullback fs hfs0 (fun j hj => (hsq j hj).1) κ.L' (Nat.lt_succ_self _)
  have hpb2 : IsPullback (fs ⟨κ.L', Nat.lt_succ_self _⟩) (T2'.toBase κ.L' ≫ ι') (T2.toBase κ.L' ≫ ι) gL :=
    hrho.paste_vert hpb1
  refine ⟨fs ⟨κ.L', Nat.lt_succ_self _⟩, hpb2, ?_, ?_⟩
  · have : Smooth gL := hg.1.1
    have hsm2 : Smooth (fs ⟨κ.L', Nat.lt_succ_self _⟩) :=
      MorphismProperty.of_isPullback (P := @Smooth) hpb2.flip inferInstance
    have hρ2 : fs ⟨κ.L', Nat.lt_succ_self _⟩ ≫ (T2.toBase κ.L' ≫ ι ≫ ρY) = (T2'.toBase κ.L' ≫ ι' ≫ ρY') ≫ f' := by
      calc fs ⟨κ.L', Nat.lt_succ_self _⟩ ≫ (T2.toBase κ.L' ≫ ι ≫ ρY)
          = (fs ⟨κ.L', Nat.lt_succ_self _⟩ ≫ T2.toBase κ.L' ≫ ι) ≫ ρY := by simp only [Category.assoc]
        _ = ((T2'.toBase κ.L' ≫ ι') ≫ gL) ≫ ρY := by rw [hpb2.w]
        _ = (T2'.toBase κ.L' ≫ ι' ≫ ρY') ≫ f' := by simp only [Category.assoc, hρ]
    have hIc : (Er.I.comap (T2.toBase κ.L' ≫ ι ≫ ρY)).comap (fs ⟨κ.L', Nat.lt_succ_self _⟩) =
        Er'.I.comap (T2'.toBase κ.L' ≫ ι' ≫ ρY') := by
      rw [← Scheme.IdealSheafData.comap_comp, hρ2, Scheme.IdealSheafData.comap_comp, ← hf.2.2.2]
    obtain ⟨v, hv, hvT⟩ := hf.2.1
    have ht : (fs ⟨κ.L', Nat.lt_succ_self _⟩).appTop ((T2.toBase κ.L' ≫ ι ≫ ρY).appTop Er.T') =
        (T2'.toBase κ.L' ≫ ι' ≫ ρY').appTop v * (T2'.toBase κ.L' ≫ ι' ≫ ρY').appTop Er'.T' := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hρ2, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        hvT, map_mul]
    refine Scheme.IdealSheafData.ext (funext fun W => Ideal.ext fun b => ?_)
    rw [hsat' W b, hSF _ _ _ inferInstance _ Ifff _ hsat W b, hIc, ht, map_mul]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.saturation_unit_mul_iff _ ((hv.map (T2'.toBase κ.L' ≫ ι' ≫ ρY').appTop.hom).map
      ((T2'.level κ.L').2.V.presheaf.map (homOfLE le_top).op).hom)).symm
  · intro j
    rw [(hsq j j.2).2.2.1, ← Scheme.IdealSheafData.comap_comp,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.tower_transition_down_comm fs (fun j hj => (hsq j hj).1.w) κ.L' j j.2.le (Nat.lt_succ_self _),
      Scheme.IdealSheafData.comap_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SecondHalf
