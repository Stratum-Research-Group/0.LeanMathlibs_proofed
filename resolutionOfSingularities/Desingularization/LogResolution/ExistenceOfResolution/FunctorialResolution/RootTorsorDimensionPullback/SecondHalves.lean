import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapsAndSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SecondHalves
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.WindowTowerPullbackExists (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) : Prop :=
  ∀ (s0 : ℕ) (X0 X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (f : X1.V ⟶ X0.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 f →
  ∀ (I : X0.V.IdealSheafData) (L : ℕ) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0)
    (J K : ∀ j, (T.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K →
    ∃ (T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1) (J1 K1 : ∀ j, (T1.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T1 (I.comap f) L Θ D J1 K1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {s : ℕ} (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρY : Y.V ⟶ Er.EE)
    (V1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ι : V1.V ⟶ Y.V) (Ka Kb I2 : V1.V.IdealSheafData) (T2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower V1)
    (J2 K2 : ∀ j, (T2.level j).2.V.IdealSheafData) (Ifff : (T2.level κ.L').2.V.IdealSheafData) : Prop :=
  IsOpenImmersion ι ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom Y V1 ι ∧
  (∀ x : Y.V, x ∈ Set.range ι.base ↔
    ∃ W : Y.V.affineOpens, x ∈ W.1 ∧ ((Er.idealSupParamPow κ.N).comap ρY).ideal W = ((Er.paramPowIdeal κ.N).comap ρY).ideal W) ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetInvariantIdealPair Er κ.N κ.h (Er.c - 1) V1 (ι ≫ ρY) Ka Kb ∧
  (∀ W : V1.V.affineOpens, I2.ideal W = Ka.ideal W * Kb.ideal W) ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T2 I2 κ.L' κ.Θ2 κ.D2 J2 K2 ∧
  ∀ (W : (T2.level κ.L').2.V.affineOpens) (g : Γ((T2.level κ.L').2.V, W.1)),
    g ∈ Ifff.ideal W ↔ ∃ k : ℕ,
      ((T2.level κ.L').2.V.presheaf.map (homOfLE le_top).op ((T2.toBase κ.L' ≫ ι ≫ ρY).appTop Er.T')) ^ k * g ∈
        (Er.I.comap (T2.toBase κ.L' ≫ ι ≫ ρY)).ideal W

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.secondHalf_comap {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hTPE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.WindowTowerPullbackExists Tr) (hPC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap.{u}) (hMC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapMulIdealSheaf.{u})
    (hFL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff.{u} p) (hOC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.WindowDataRestrictsToOpens.{u} p) (hSat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SaturationSheafExists.{u}) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap.{u} p)
    {Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (f' : Er'.EE ⟶ Er.EE) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f') (hr : Er'.r0 = Er.r0)
    (hc : Er'.c = Er.c ∨ Er'.I = ⊤) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (hN : 2 ≤ κ.N) (hh : κ.h + 3 ≤ κ.N)
    {s : ℕ} (Y Y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (gL : Y'.V ⟶ Y.V) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom Y Y' gL) (ρY : Y.V ⟶ Er.EE) (ρY' : Y'.V ⟶ Er'.EE)
    (hρ : ρY' ≫ f' = gL ≫ ρY) (hYπ : Y.π = Er.boundaryIdeal.comap ρY)
    (V1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ι : V1.V ⟶ Y.V) (Ka Kb I2 : V1.V.IdealSheafData) (T2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower V1)
    (J2 K2 : ∀ j, (T2.level j).2.V.IdealSheafData) (Ifff : (T2.level κ.L').2.V.IdealSheafData)
    (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ Er Y ρY V1 ι Ka Kb I2 T2 J2 K2 Ifff) :
    ∃ (V1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ι' : V1'.V ⟶ Y'.V) (Ka' Kb' I2' : V1'.V.IdealSheafData) (T2' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower V1')
      (J2' K2' : ∀ j, (T2'.level j).2.V.IdealSheafData) (Ifff' : (T2'.level κ.L').2.V.IdealSheafData),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ Er' Y' ρY' V1' ι' Ka' Kb' I2' T2' J2' K2' Ifff' := by
  classical
  obtain ⟨hι, hιD, hrg, hK12, hI2, hT2, -⟩ := H
  let prop : Y'.V.affineOpens → Prop := fun W =>
    ((Er'.idealSupParamPow κ.N).comap ρY').ideal W = ((Er'.paramPowIdeal κ.N).comap ρY').ideal W
  let Uo : Y'.V.Opens := ⨆ (W : {W : Y'.V.affineOpens // prop W}), W.1.1
  have hUo : ∀ x, x ∈ Uo ↔ ∃ W : Y'.V.affineOpens, x ∈ W.1 ∧ prop W := by
    intro x
    simp only [Uo, TopologicalSpace.Opens.mem_iSup]
    constructor
    · rintro ⟨⟨W, hW⟩, hx⟩
      exact ⟨W, hx, hW⟩
    · rintro ⟨W, hx, hW⟩
      exact ⟨⟨W, hW⟩, hx⟩
  obtain ⟨V1', ι', hι', hιD', hrg'⟩ := hOC s Y' Uo
  have hlft : LocallyOfFiniteType Y.str := Y.crs.2.1
  have hIN : (Er'.idealSupParamPow κ.N).comap ρY' = ((Er.idealSupParamPow κ.N).comap ρY).comap gL := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_interiorIdealPow hPC f' hf, ← Scheme.IdealSheafData.comap_comp, hρ, Scheme.IdealSheafData.comap_comp]
  have hTN : (Er'.paramPowIdeal κ.N).comap ρY' = ((Er.paramPowIdeal κ.N).comap ρY).comap gL := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_rootIdealPow hPC f' hf, ← Scheme.IdealSheafData.comap_comp, hρ, Scheme.IdealSheafData.comap_comp]
  have : Smooth gL := hg.1.1
  have := hι
  have := hι'
  have hsub : Set.range (ι' ≫ gL).base ⊆ Set.range ι.base := by
    rintro _ ⟨x, rfl⟩
    have hx : ι'.base x ∈ Uo := by
      have : ι'.base x ∈ Set.range ι'.base := ⟨x, rfl⟩
      rw [hrg'] at this
      exact this
    obtain ⟨W, hxW, hW⟩ := (hUo _).1 hx
    have h1 : ∃ W' : Y'.V.affineOpens, ι'.base x ∈ W'.1 ∧
        (((Er.idealSupParamPow κ.N).comap ρY).comap gL).ideal W' = (((Er.paramPowIdeal κ.N).comap ρY).comap gL).ideal W' :=
      ⟨W, hxW, by rw [← hIN, ← hTN]; exact hW⟩
    obtain ⟨W0, h0, he0⟩ := (hFL Y.V Y'.V Y.str hlft gL inferInstance _ _ _).1 h1
    exact (hrg _).2 ⟨W0, h0, he0⟩
  let g1 : V1'.V ⟶ V1.V := IsOpenImmersion.lift ι (ι' ≫ gL) hsub
  have hfac : g1 ≫ ι = ι' ≫ gL := IsOpenImmersion.lift_fac _ _ _
  have hsg1 : Smooth g1 :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsOpenImmersion.isPullback_lift_id (ι' ≫ gL) ι hsub).flip
      (inferInstance : Smooth (ι' ≫ gL))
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
  have hπV1 : V1.π = Er.boundaryIdeal.comap (ι ≫ ρY) := by
    rw [hιD.1.2.1, hYπ, Scheme.IdealSheafData.comap_comp]
  have hρ1 : (ι' ≫ ρY') ≫ f' = g1 ≫ (ι ≫ ρY) := by
    rw [Category.assoc, hρ, ← Category.assoc, ← hfac, Category.assoc]
  have hK' := hK Er Er' f' hf hr hc κ.N κ.h hN hh s V1 V1' g1 (ι ≫ ρY) (ι' ≫ ρY') hg1 hρ1 hπV1 hUU Ka Kb hK12
  obtain ⟨T2', J2', K2', hT2'⟩ := hTPE s V1 V1' g1 hg1 I2 κ.L' κ.Θ2 κ.D2 T2 J2 K2 hT2
  obtain ⟨Ifff', hsat⟩ := hSat (T2'.level κ.L').2.V (Er'.I.comap (T2'.toBase κ.L' ≫ ι' ≫ ρY'))
    ((T2'.toBase κ.L' ≫ ι' ≫ ρY').appTop Er'.T')
  refine ⟨V1', ι', Ka.comap g1, Kb.comap g1, I2.comap g1, T2', J2', K2', Ifff', hι', hιD', ?_, hK',
    hMC _ _ g1 Ka Kb I2 hI2, hT2', hsat⟩
  intro x
  rw [hrg']
  exact hUo x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SecondHalves
