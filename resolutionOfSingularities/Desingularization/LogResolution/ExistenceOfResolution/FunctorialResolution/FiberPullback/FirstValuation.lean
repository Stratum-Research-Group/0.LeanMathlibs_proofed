import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.StageBoundary
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapsAndSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SecondHalves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FirstValuation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.first_valuation_pullback (hPC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap.{u}) (hMC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapMulIdealSheaf.{u}) (hFL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap.{u} p)
    (hKU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s}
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
    ∃ g1 : V1'.V ⟶ V1.V, IsPullback g1 ι' ι gL ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom V1 V1' g1 ∧ I2' = I2.comap g1 := by
  obtain ⟨hι, hιD, hrg, hK12, hI2, -, -⟩ := H
  obtain ⟨hι', hιD', hrg', hK12', hI2', -, -⟩ := H'
  have hlft : LocallyOfFiniteType Y.str := Y.crs.2.1
  have hlft' : LocallyOfFiniteType Y'.str := Y'.crs.2.1
  have hIN : (Er'.idealSupParamPow κ.N).comap ρY' = ((Er.idealSupParamPow κ.N).comap ρY).comap gL := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_interiorIdealPow hPC f' hf, ← Scheme.IdealSheafData.comap_comp, hρ, Scheme.IdealSheafData.comap_comp]
  have hTN : (Er'.paramPowIdeal κ.N).comap ρY' = ((Er.paramPowIdeal κ.N).comap ρY).comap gL := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_rootIdealPow hPC f' hf, ← Scheme.IdealSheafData.comap_comp, hρ, Scheme.IdealSheafData.comap_comp]
  have : Smooth gL := hg.1.1
  have := hι
  have := hι'
  have hrange : ∀ x : Y'.V, x ∈ Set.range ι'.base ↔ gL.base x ∈ Set.range ι.base := by
    intro x
    rw [hrg' x, hrg (gL.base x), hIN, hTN]
    exact hFL Y.V Y'.V Y.str hlft gL inferInstance _ _ x
  have hsub : Set.range (ι' ≫ gL).base ⊆ Set.range ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (hrange _).1 ⟨x, rfl⟩
  let g1 : V1'.V ⟶ V1.V := IsOpenImmersion.lift ι (ι' ≫ gL) hsub
  have hfac : g1 ≫ ι = ι' ≫ gL := IsOpenImmersion.lift_fac _ _ _
  have hpb : IsPullback g1 ι' ι gL :=
    IsOpenImmersion.isPullback g1 ι' ι gL hfac.symm
      (TopologicalSpace.Opens.ext (Set.ext fun x => (hrange x).symm))
  have hsg1 : Smooth g1 := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
  have hpre : ∀ S : Set Y.V, ι' ⁻¹' (gL ⁻¹' S) = g1 ⁻¹' (ι ⁻¹' S) := by
    intro S
    ext x
    simp only [Set.mem_preimage]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hfac]
  have hg1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom V1 V1' g1 := by
    refine ⟨⟨hsg1, ?_, ?_⟩, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.spec_localIntegers_hom_ext _ _⟩
    · rw [hιD'.1.2.1, hg.1.2.1, ← Scheme.IdealSheafData.comap_comp, ← hfac, Scheme.IdealSheafData.comap_comp,
        ← hιD.1.2.1]
    · intro m
      rw [hιD'.1.2.2 m, hg.1.2.2 m, hιD.1.2.2 m, hpre]
    · rw [hιD'.2.1, hg.2.1, ← Scheme.IdealSheafData.comap_comp, ← hfac, Scheme.IdealSheafData.comap_comp,
        ← hιD.2.1]
    · exact hιD'.2.2.1.trans (hg.2.2.1.trans hιD.2.2.1.symm)
  have hUU : ∀ x : V1.V, ∃ W : V1.V.affineOpens, x ∈ W.1 ∧
      ((Er.idealSupParamPow κ.N).comap (ι ≫ ρY)).ideal W = ((Er.paramPowIdeal κ.N).comap (ι ≫ ρY)).ideal W := by
    intro x
    obtain ⟨W, hxW, hW⟩ := (hrg (ι.base x)).1 ⟨x, rfl⟩
    have := (hFL Y.V V1.V Y.str hlft ι inferInstance ((Er.idealSupParamPow κ.N).comap ρY) ((Er.paramPowIdeal κ.N).comap ρY) x).2
      ⟨W, hxW, hW⟩
    simpa only [Scheme.IdealSheafData.comap_comp] using this
  have hUU' : ∀ x : V1'.V, ∃ W : V1'.V.affineOpens, x ∈ W.1 ∧
      ((Er'.idealSupParamPow κ.N).comap (ι' ≫ ρY')).ideal W = ((Er'.paramPowIdeal κ.N).comap (ι' ≫ ρY')).ideal W := by
    intro x
    obtain ⟨W, hxW, hW⟩ := (hrg' (ι'.base x)).1 ⟨x, rfl⟩
    have := (hFL Y'.V V1'.V Y'.str hlft' ι' inferInstance ((Er'.idealSupParamPow κ.N).comap ρY') ((Er'.paramPowIdeal κ.N).comap ρY') x).2
      ⟨W, hxW, hW⟩
    simpa only [Scheme.IdealSheafData.comap_comp] using this
  have hπV1 : V1.π = Er.boundaryIdeal.comap (ι ≫ ρY) := by
    rw [hιD.1.2.1, hYπ, Scheme.IdealSheafData.comap_comp]
  have hρ1 : (ι' ≫ ρY') ≫ f' = g1 ≫ (ι ≫ ρY) := by
    rw [Category.assoc, hρ, ← Category.assoc, ← hfac, Category.assoc]
  have hKp := hK Er Er' f' hf hr hc κ.N κ.h hN hh s V1 V1' g1 (ι ≫ ρY) (ι' ≫ ρY') hg1 hρ1 hπV1 hUU Ka Kb hK12
  have hOver : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataOverRootedSetup Er' κ.N V1' (ι' ≫ ρY') := by
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.spec_localIntegers_hom_ext _ _, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.comap_le_of_local_eq Er' κ.N _ hUU'⟩
    · rw [hιD'.1.2.1, hYπ', Scheme.IdealSheafData.comap_comp]
      rfl
    · rw [hιD'.2.1, hYT', Scheme.IdealSheafData.comap_comp]
  obtain ⟨hKa, hKb⟩ := (hKU Er' κ.N κ.h hN hh s V1' (ι' ≫ ρY') hOver).2 Ka' Kb' (Ka.comap g1) (Kb.comap g1)
    hK12' hKp
  refine ⟨g1, hpb, hg1, Scheme.IdealSheafData.ext (funext fun W => ?_)⟩
  show I2'.ideal W = (I2.comap g1).ideal W
  rw [hI2' W, hKa, hKb, hMC _ _ g1 Ka Kb I2 hI2 W]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FirstValuation
